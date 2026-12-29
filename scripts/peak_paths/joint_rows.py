"""Integer and rational regressions for the local motion tests of JointRows."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

assert __debug__


def dif(a):
    return [y-x for x, y in zip(a, a[1:])]


def energy(a):
    return sum(x*x for x in dif(a))


def motions():
    rng = Random(248100)
    sizes = changes = 0
    for m in range(1, 16):
        for _ in range(300):
            u = [rng.randrange(101) for _ in range(m+2)]
            v = [0] + [rng.randint(-t, 100-t) for t in u[1:-1]] + [0]
            slack = [rng.randrange(40) for _ in range(m+1)]
            g = [-x for x in dif(dif(u))]
            inc = energy(v) + 2*sum(a*b for a, b in zip(g, v[1:-1]))
            assert energy([a+b for a, b in zip(u, v)])-energy(u) == inc
            d = [s+y*y+(2*x-100)*y for s, x, y in zip(slack, dif(u), dif(v))]
            assert sum(d) == inc + sum(slack)
            # scale by m+1, and express the normal correction in slack units
            w = [0]
            for y in d:
                w.append(w[-1]+sum(d)-(m+1)*y)
            assert w[-1] == 0
            assert all((m+1)*x+y == sum(d) for x, y in zip(d, dif(w)))
            # normalized squared chord defect
            assert (m+1)*energy(u)-(u[-1]-u[0])**2 == sum(
                (a-b)**2 for a, b in combinations(dif(u), 2))
            sizes += 1
            for i, j in combinations(range(1, m+1), 2):
                t = rng.randrange(1, 201)
                v = [0]*(m+2)
                v[i], v[j] = t, -t
                assert energy(v) == 2*t*t*(2+(j-i == 1))
                changes += 1
    return sizes, changes


def boxes():
    """Independently enumerate integer points and the possible cut vertices."""
    rng = Random(9954)
    count = vertices = opt = 0
    for m in range(1, 6):
        for _ in range(80):
            u = [rng.randrange(5) for _ in range(m+2)]
            box = []
            for x in u[1:-1]:
                while True:
                    a, b = -rng.randrange(x+1), rng.randrange(5-x)
                    if b > a:
                        box.append((a, b))
                        break
            def value(v):
                return energy([u[0]] + [x+y for x, y in zip(u[1:], v)] + [u[-1]])

            candidates = {v for v in product(*box) if sum(v) >= 0}
            for j in range(m):
                for w in product(*(box[:j]+box[j+1:])):
                    z = -sum(w)
                    if box[j][0] <= z <= box[j][1]:
                        candidates.add(w[:j]+(z,)+w[j:])
            vertices += len(candidates)
            top = max(map(value, candidates))
            for v in product(*(range(a, b+1) for a, b in box)):
                if sum(v) >= 0:
                    assert value(v) <= top
                    assert value(v) != top or v in candidates
                    count += 1
            if top == energy(u):
                opt += 1
                assert sum(a < 0 < b for a, b in box) <= 1
                g = [-x for x in dif(dif(u))]
                for i, (_, p) in enumerate(box):
                    for j, (r, _) in enumerate(box):
                        if i != j and p > 0 > r:
                            assert g[j]-g[i] >= (2+(abs(i-j) == 1))*min(p, -r)
    return count, vertices, opt


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for p, b in sorted(basis.items()):
            if v[p]:
                v = [x-v[p]*y for x, y in zip(v, b)]
        if any(v):
            p = next(i for i, x in enumerate(v) if x)
            basis[p] = [x/v[p] for x in v]
    return len(basis)


def strings():
    """Exercise the removal order, including cases singular before removal."""
    rng = Random(451)
    checked = full = singular = 0
    for m in range(2, 8):
        # Components here are synthetic variables, with fixed end vertices.
        for _ in range(200):
            n = rng.randint(2, m)
            blocks = [list(range(n))]
            for j in range(rng.randrange(n+1)):
                blocks.append(rng.sample(range(n), rng.randint(1, n)))
            u = [rng.randrange(1, 9) for _ in range(n)]
            unit = [[int(i == j) for j in range(n)] for i in range(n)]
            rest, chord = list(range(n)), []
            low_rank = False
            while rest:
                mat = []
                for block in blocks:
                    f = [0]+[u[i] for i in block]+[9]
                    ids = [None]+block+[None]
                    j = 1
                    while j < len(ids)-1:
                        if ids[j] not in rest:
                            j += 1
                            continue
                        a = j
                        vec = [0]*n
                        while ids[j] in rest:
                            vec[ids[j]] += 2*f[j]-f[j-1]-f[j+1]
                            j += 1
                        mat.append([vec[i] for i in rest])
                        # differential of the chord quantity divided by 2
                        vec = [(j-a+1)*x for x in vec]
                        if ids[a-1] is not None:
                            vec[ids[a-1]] += (j-a+1)*(f[a-1]-f[a])+f[j]-f[a-1]
                        if ids[j] is not None:
                            vec[ids[j]] += (j-a+1)*(f[j]-f[j-1])-f[j]+f[a-1]
                        chord.append(vec)
                r = rank(mat)
                low_rank |= r < len(rest)
                chosen = next((i for i in rest if rank(
                    mat+[[unit[i][j] for j in rest]]) == r), None)
                if chosen is None:
                    break
                rest.remove(chosen)
            checked += 1
            if not rest:
                assert rank(chord) == n
                full += 1
                singular += int(low_rank)
    return checked, full, singular


if __name__ == "__main__":
    print("strings, exchanges:", *motions())
    print("box points, tested vertices, maximizing origins:", *boxes())
    print("matrices, completed, rank loss during removal:", *strings())
