"""Integer certificate for isolation of the 120-site staggered mesh.

Usage from the root of the checkout:
    python3 -S -B scripts/check_j120_reflections.py
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from check_j120_moments import (N, T, DEN, LABELS, ONE, Z, fixed, add, edge,
                                certificate, project, pos_def)

M, K = 19, 11
D = 10**7
DIAG = [(i, j) for i, j in combinations(range(N), 2)
        if edge(i, j) and LABELS[i][1] != LABELS[j][1]]
HOR = [(i, j) for i, j in combinations(range(N), 2)
       if edge(i, j) and LABELS[i][1] == LABELS[j][1]]


def check_path():
    assert len(DIAG) == 209 and len(HOR) == 108
    path = []
    for a in range(M*K+1):
        i, j = a % (2*M), a % (2*K)
        path.append(LABELS.index((min(i, 2*M-i), min(j, 2*K-j))))
    assert path[0] == 0 and path[-1] == N-1
    assert sorted(tuple(sorted(pair)) for pair in zip(path, path[1:])) == DIAG
    signs = [set() for _ in LABELS]
    for i, j in DIAG:
        x, y = LABELS[i]
        r, s = LABELS[j]
        assert abs(x-r) == abs(y-s) == 1
        for p in i, j:
            signs[p].add((x-r)*(y-s))
    assert all(v == {-1, 1} for v in signs[1:-1])
    # Each horizontal edge is routed through an apex in each available
    # adjacent row with equal weights. Count contributions to sum |du|^2.
    usage = dict.fromkeys(DIAG, 0)
    for i, j in HOR:
        x, y = LABELS[i]
        assert LABELS[j] == (x+2, y)
        for t in (y-1, y+1):
            if 0 <= t <= K:
                k = LABELS.index((x+1, t))
                for p in (i, j):
                    usage[tuple(sorted((k, p)))] += 2 if y in (0, K) else 1
    assert max(usage.values()) <= 3
    print("reflected path and horizontal routing checked")


def check_quadratic_form():
    # 48200 times C + 20 A - (67/100) E.
    a = [[0]*(2*N) for _ in range(2*N)]

    def square(weight, pairs):
        for i, x in pairs:
            for j, y in pairs:
                a[i][j] += weight*x*y

    for i, j in DIAG:
        x, y = LABELS[i]
        r, t = LABELS[j]
        v, w = 11*(r-x), 19*(t-y)
        square(2*20*100, [(2*i, -v), (2*i+1, -w), (2*j, v), (2*j+1, w)])
        for k in (0, 1):
            square(-2*482*67, [(2*i+k, -1), (2*j+k, 1)])
    for i, (x, y) in enumerate(LABELS):
        weight = 20*100*(1 if x in (0, M) and y in (0, K) else 2)
        if x in (0, M):
            square(weight, [(2*i, 22)])
        if y in (0, K):
            square(weight, [(2*i+1, 38)])
    for i, j in HOR:
        square(2*100, [(2*i, -22), (2*j, 22)])
    pos_def(a)
    print("positive definite displacement form of order", 2*N)


def table(tri, h):
    for i in tri:
        a = 2*i
        yield (0, i), {(): ONE, (a, a): -ONE, (a+1, a+1): -ONE}
        for k, (x, m) in enumerate(zip(LABELS[i], (M, K))):
            if x == 0:
                yield (1, i, k), {(a+k,): ONE}
            if x == m:
                yield (2, i, k), {(a+k,): -ONE}
    root = fixed(482).root()
    for i, j in combinations(tri, 2):
        assert edge(i, j)
        q = fixed(1, D)
        if LABELS[i][1] == LABELS[j][1]:
            q += fixed(1, 482)
        pol = {(): q/h}
        for k, w in enumerate((11, 19)):
            a, b = 2*i+k, 2*j+k
            pol[a,] = fixed(w*(LABELS[i][k]-LABELS[j][k]))/root
            pol[b,] = -pol[a,]
            pol[a, a] = pol[b, b] = h/2
            pol[a, b] = -h
        yield (3, i, j), pol


def check_energy(radius, limit):
    h = fixed(radius, 1000)
    path = Path(__file__).with_name("j120_reflect_%03d.txt" % radius)
    rows = (list(map(int, line.split())) for line in path.read_text().splitlines())
    # The common checker reads data at denominator 10^7. Multiply the
    # target by 100 to read these integer certificates at 10^9.
    scale = 10**9 // DEN
    assert scale*DEN == 10**9
    out = {}
    for i, j in DIAG:
        for k in (0, 1):
            a, b = 2*i+k, 2*j+k
            add(out, (a, a), 2*scale*h*h)
            add(out, (b, b), 2*scale*h*h)
            add(out, (a, b), -4*scale*h*h)
    certificate(rows, out, table=lambda tri: table(tri, h))
    sums = project(out)
    constant = sums.pop(())
    assert len(sums) == 11697
    error = sum(x.size() for x in sums.values())
    upper = F(constant.r+error, T*scale) + F(836, D)
    ceiling = -((-upper*10**6)//1)
    print("radius x1000", radius, "Z upper x10^6", ceiling)
    assert upper < F(limit, 1000)


def check_finish():
    assert 240*(F(1, 482)+F(1, D)) < F(498, 1000)
    # (.67-.498-22.5*Z)*Z <= .67*836*s.
    z = F(7, 1000)
    for _ in range(3):
        c = F(67, 100)-F(498, 1000)-F(45, 2)*z
        assert c > 0
        factor = F(67, 100)*836/c
        z = factor/D
    assert factor < 3600 and 3600**2 < 2*D
    print("Z <= 3600 s and the strict chord inequality checked")


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_path()
    check_quadratic_form()
    for r, h in [(250, 322), (161, 88), (44, 7)]:
        check_energy(r, h)
    check_finish()


if __name__ == "__main__":
    main()
