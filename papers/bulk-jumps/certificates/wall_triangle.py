"""Finite checks for WallTriangle, with integer P,Q and V=0, U=100.

The first pass exhausts the compressed sign test at N=d=2 (and both
wall signs when d=1).  The second builds full meshes from the wall out.
These checks are independent of the compactness and score estimates.
"""
from collections import Counter
from itertools import product
from random import Random

rng = Random(20270101)
events = Counter()


def sites(size):
    for i in range(size+1):
        for j in range(i, size+1):
            yield i, j


def backward(data, size):
    return {(size-j, size-i): (-q, -p) for (i, j), (p, q) in data.items()}


def verify(data, n, d, collar):
    size = 8*n
    for i, j in sites(size):
        p, q = data[i, j]
        assert p >= q
        if i == j:
            assert p == q
        else:
            assert data[i, j-1][0] <= p
            assert data[i+1, j][1] >= q
        if i > 0 and j < size:
            pp, qq = data[i-1, j+1]
            assert pp-qq >= p-q
        if collar and j-i >= d:
            assert abs(p-q-200) <= 10 and abs(p+q) <= 10


def fill(data, n, d):
    size = 8*n
    verify(data, n, d, True)
    witnesses = [[j for j in range(i, size+1) if data[i, j][1] > 0]
                 for i in range(2*n, 4*n+1)]
    flip = [] in witnesses
    if flip:
        a, b = 0, size - (2*n + witnesses.index([]))
        old = backward(data, size)
    else:
        a, b = 0, max(map(max, witnesses))
        old = data
    assert 4*n <= b-a <= 6*n
    assert all(old[i, b][0] >= 0 for i in range(a, b+1))
    f = {k: max([0]+[old[a, j][1] for j in range(k, b+1)])
         for k in range(a+1, b)}
    new = old.copy()
    nonzero = 0
    for i in range(a+1, b):
        for j in range(i, b):
            p, q = f[i], f[j]
            new[i, j] = p, q
            assert 0 <= p-q <= 110 and abs(p+q) <= 220
            nonzero += (p, q) != (0, 0)
    assert nonzero <= 6*d*n
    events["time reversal" if flip else "original orientation"] += 1
    events["variable profile"] += bool(nonzero)
    events["distinct nonconstant levels"] += len(set(f.values())) > 2
    if flip:
        new = backward(new, size)
    verify(new, n, d, False)
    events["full arrays"] += 1


def generate(n, d, mode):
    size = 8*n
    data = {}
    for i in range(size+1):
        if mode == 0:
            v = rng.randint(1, 95)
        elif mode == 1:
            v = rng.randint(-95, -1)
        else:
            v = rng.randint(-95, 95)
        data[i, i] = v, v
    for dx in range(1, size+1):
        for i in range(size+1-dx):
            j = i+dx
            lo = data[i, j-1][0]
            hi = data[i+1, j][1]
            p0, q0 = data.get((i+1, j-1), (0, 0))
            width = p0-q0
            if dx < d:
                p = rng.randint(max(lo, width-97), 97)
                q = rng.randint(-97, min(hi, p-width))
            else:
                p = rng.randint(max(98, lo, width-102), 102)
                q = rng.randint(-102, min(-98, hi, p-width))
            data[i, j] = p, q
    return data


def check_signs(n, d):
    # Only keep locations with 2n<=i<=4n and j-i<d. A cell is either
    # a high witness (Q>0), a low one (P<0), or neutral.  Incompatible
    # signs in a row or column are discarded.  This strictly enlarges
    # the set of realizable arrays.
    cells = [(i, j) for i in range(2*n, 4*n+1) for j in range(i, i+d)]
    for sig in product((-1, 0, 1), repeat=len(cells)):
        pos = [ij for ij, z in zip(cells, sig) if z == 1]
        neg = [ij for ij, z in zip(cells, sig) if z == -1]
        if any((i == k and j <= l) or (j == l and i <= k)
               for i, j in pos for k, l in neg):
            continue
        if len({i for i, j in pos}) == 2*n+1:
            b = max(j for i, j in pos)
            assert 4*n <= b < 5*n and all(l != b for k, l in neg)
            events["forced upper column"] += 1
        events["sign patterns"] += 1


if __name__ == "__main__":
    for d in (1, 2):
        check_signs(2, d)
    for n in (2, 3, 5, 8):
        for d in sorted({1, min(3, n), n}):
            for k in range(96):
                data = generate(n, d, k % 4)
                fill(data, n, d)
                fill(backward(data, 8*n), n, d)
    # Force several actual changes of F near a corner, even at the
    # shortest physical horizontal pairs.
    for n in (3, 4, 7, 10):
        for d in range(3, n+1):
            data = {(i, j): ((95-i, 95-j) if j-i < d else (100, -100))
                    for i, j in sites(8*n)}
            fill(data, n, d)
            fill(backward(data, 8*n), n, d)
    assert events["distinct nonconstant levels"] and events["forced upper column"]
    print(dict(events))
