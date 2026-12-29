"""Independent finite checks for MarkedWork and WallThreshold.

Use small, mutually different projection tables and all compatible markings.
Check the exact real gate formula on integer inputs including negative ties.
Also count powers directly from dimensions. No geometric or jump assertion
is inferred from these finite computations.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def gate(a, k, i):
    if k >= i:
        return min(a[i:k + 1])
    return max(a[k:i + 1])


def trial(a, b, s, radius, cells, fixed):
    # a and b are the independent post-correction projection tables.
    n = len(a)
    marks = {(q, p): a[q+p][q] for q, p in cells if q+p in fixed}
    assert all(t == b[q+p][p] and abs(t-s[q+p]) <= radius
               for (q, p), t in marks.items())
    assert all(t <= v for (q, p), t in marks.items()
               for (x, y), v in marks.items() if x >= q and y >= p)
    w = {}
    for q, p in cells:
        j = q+p
        raw = max([-3*radius] +
                  [min(t, gate(a[j], x, q), gate(b[j], y, p))
                   for (x, y), t in marks.items()])
        w[q, p] = max(s[j]-radius, min(s[j]+radius, raw))
    assert all(w[k] == t for k, t in marks.items())
    for q, p in cells:
        j = q+p
        if j+1 < n:
            assert w[q, p] <= min(w[q+1, p], w[q, p+1])
        if q > 0:
            dh = w[q, p] - w[q-1, p+1]
            assert min(0, b[j][p]-b[j][p+1]) <= dh <= max(0, a[j][q]-a[j][q-1])
            if j in fixed:
                assert dh == a[j][q]-a[j][q-1]


def exhaustive(n):
    cells = [(q, p) for p in range(n) for q in range(n-p)]
    total = 0
    for steps in product(range(n+1), repeat=2*n):
        a = [[2*int(j >= i)-1 for i in steps[:n]] for j in range(n)]
        b = [[2*int(j >= i)-1 for i in steps[n:]] for j in range(n)]
        allowed = [j for j in range(n) if all(a[j][i] == b[j][j-i]
                                                 for i in range(j+1))]
        for flags in product((False, True), repeat=len(allowed)):
            fixed = {k for k, f in zip(allowed, flags) if f}
            bad = any(x+y in fixed and p+q in fixed and x >= q and y >= p and
                      a[q+p][q] > a[x+y][x]
                      for q, p in cells for x, y in cells)
            if not bad:
                trial(a, b, [0]*n, 1, cells, fixed)
                total += 1
    return total


def random_tables(seed, repeats):
    # Vary the row offsets, impose the coincident values and cone order on
    # the marked sites, then fill each column independently in the gaps.
    rng = Random(seed)
    for _ in range(repeats):
        n = rng.randrange(2, 14)
        r = rng.randrange(1, 8)
        cells = [(q, j-q) for j in range(n) for q in range(j+1)]
        s = [0]
        for j in range(1, n):
            s.append(s[-1]+rng.randrange(4))
        fixed = {j for j in range(n) if rng.randrange(3) == 0}
        values = {}
        for q, p in cells:
            j = q+p
            if j not in fixed:
                continue
            floor = max([s[j]-r]+[t for (x, y), t in values.items()
                                    if x <= q and y <= p])
            values[q, p] = rng.randint(floor, s[j]+r)

        def table(axis):
            rows = [[0]*n for j in range(n)]
            for i in range(n):
                floor = -2*r
                for j in range(n):
                    at = (i, j-i) if axis == 0 else (j-i, i)
                    if at in values:
                        t = values[at]
                    else:
                        top = min([s[-1]+2*r] +
                                  [v for k, v in values.items()
                                   if k[axis] == i and sum(k) > j])
                        t = rng.randint(floor, top)
                    assert floor <= t
                    rows[j][i] = floor = t
            return rows

        trial(table(0), table(1), s, r, cells, fixed)
    return repeats


def contact_checks():
    # Rational unit directions (a,b). Test the inputs before division by
    # sqrt(3) using the larger error |1-a|, including horizontal contacts.
    for i in range(-2500, 2501):
        t = F(i, 10000)
        a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        assert a*a+b*b == 1
        assert 1-a <= abs(b)/2
        for jump in [b-(1-a), b, b+(1-a)]:
            assert b*jump >= jump*jump/2


def powers():
    lam = F(11, 96)
    for z, u, broken in [(0, 0, False), (F(1,16), F(1,32), False),
                         (F(1,16), F(1,32), True),
                         (F(3,32), 0, True), (lam, 0, True)]:
        U, R, A, B = 1-z-u, 1-2*z, -1+4*z, 2*z
        Q, S, sigma = -1+6*z, 2*z, -2
        T = max(B+A, Q)
        if broken:
            D = max(-F(3,4)+S, S-U, F(3,2)*B-1, 2*B+2*A,
                    u-F(2,3)+F(2,3)*A+F(1,2), u+R+sigma, u+A, 2*B-1)
        else:
            D = max(T, u+A)
        body, repeat = U-1+R-1, 4*(1-U)
        L = u+sigma+R+T
        P = 2*u+sigma+R+2*A+2-U
        assert L == -2+4*z+u and P == -2+7*z+3*u
        assert D+body <= -F(27,32) and D+repeat <= -F(1,20)
        assert L+body == -2+z <= -2+lam
        assert max(P, L+repeat) <= -2+8*lam == -F(13,12)
        M = max(-F(1,2)-3*lam, -F(27,32))
        assert L+body-M <= -F(25,24)
        assert M+2 == F(37,32)
    for eta in [F(0), F(1,6)]:
        s = eta/100
        g = F(1,6)-s
        assert g > F(1,10)
        assert max(F(37,32), 1+F(1,6)-eta)+s-1-g <= -2*s


if __name__ == "__main__":
    powers()
    print("WallThreshold: affine powers OK")
    contact_checks()
    print("5001 rational contact directions OK")
    print("Exhaustive binary pairs:", exhaustive(3))
    print("Random integer projection pairs:", random_tables(9343211, 9000))
