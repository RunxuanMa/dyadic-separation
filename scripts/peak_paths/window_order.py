"""Independent checks for WindowOrder.md. Python standard library only.

The finite-support tests use rational arcs whose rotation periods exceed
the support sizes. The table of orbit limits uses enclosures of sqrt(3).
No sampling assertion is used as a universal inequality.
"""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt

from levels import parameters

if not __debug__:
    raise SystemExit("Use assertions for this check.")


def solve(eq):
    # The last column is the common right side, 1.
    a = [list(row) + [F(1)] for row in eq]
    for j in range(len(a)):
        p = next((i for i in range(j, len(a)) if a[i][j]), None)
        if p is None:
            return
        a[j], a[p] = a[p], a[j]
        a[j] = [v/a[j][j] for v in a[j]]
        for i, row in enumerate(a):
            if i != j and row[j]:
                a[i] = [v-row[j]*w for v, w in zip(row, a[j])]
    return tuple(row[-1] for row in a)


def dot(a, b):
    return sum(u*v for u, v in zip(a, b))


def samples(z, sites):
    cuts = sorted({F(0), F(1), *sites, *((u-z) % 1 for u in sites)})
    for a, b in zip(cuts, cuts[1:]):
        yield (a+b)/2, b-a


def vertices(z, sites):
    # Require every site positive here. Smaller supports are enumerated
    # separately. Solve the original variable-mass system directly.
    b = len(sites)
    rows = {tuple(z-int((u-t) % 1 < z) for u in sites)
            for t, _ in samples(z, sites)}
    tested = 0
    results = set()
    for eq in combinations(rows, b):
        tested += 1
        w = solve(eq)
        if not w or min(w) <= 0 or max(dot(row, w) for row in rows) > 1:
            continue
        C = 1/(b*z % 1)
        assert w == (C,)*b and gcd(b, int(b*z)) == 1
        assert {1-dot(row, w) for row in rows} == {0, C}
        results.add((sum(w), C))
    return tested, results


def steps(z):
    H, P, q, c = 0, -1, 1, 1
    while True:
        h, p = H+q, P+c
        d0, d1, L = H*z-P, h*z-p, c-q*z
        if not d1:
            return
        assert 0 < d1 < d0 <= 1 and d0 == d1+L
        A, B = 1/d0, 1/d1
        assert h*B-H*A == A*B
        yield H, P, h, p, A, B
        j = L//d1
        if L == j*d1:
            return
        H, P, q, c = h, p, q+j*h, c+j*p


def verify(z, vertices_list):
    checks = 0
    for H, P, h, p, A, B in steps(z):
        for R, C in vertices_list:
            # For smaller u and larger u check the extreme slope and mass.
            t = (R-H*A)/(A*B)
            assert C <= (1-t)*A+t*B
            for u in {1/B, 1/A, (1/B+1/A)/2, min(1/A, max(1/B, 1/C))}:
                assert min(1, C*u) <= (1-t)*A*u+t
                if 1/B < u < 1/A:
                    assert (min(1, C*u) == (1-t)*A*u+t) == (R in (H*A, h*B))
                checks += 1
        sites = [tuple(((2*i-b+1)*z+d)/2 % 1 for i in range(b))
                 for b, d in ((H, P), (h, p))]
        for atoms in sites:
            assert set(atoms) == {(-x) % 1 for x in atoms}
        hist = {}
        for x, length in samples(z, sites[0]+sites[1]):
            key = tuple(1+C*(sum((u-x) % 1 < z for u in atoms)-len(atoms)*z)
                        for atoms, C in zip(sites, (A, B)))
            hist[key] = hist.get(key, 0)+length
        assert hist.pop((0, 0), 0) == 1-1/A
        assert hist == {(A, 0): 1/A-1/B, (A, B): 1/B}
        for t in [F(1, 9), F(1, 2), F(8, 9)]:
            var = sum(length*((1-t)*u+t*v)**2 for (u, v), length in hist.items())-1
            assert var == A-1+(B-A)*t*t
    return checks


def table():
    unit = 10**25
    a = F(isqrt(3*unit*unit), unit)
    b = a+F(1, unit)
    assert a*a < 3 < b*b
    for x, y, h, expected in (
        (1, 2, 2, 6180538), (-2, 3, 2, 2051429),
        (-2, 3, 4, 21603781), (3, 4, 4, 4293397),
        (-1, 4, 4, 7353380), (-1, 4, 7, 49121453), (19, 12, 12, 231845682)):
        D, u = parameters(x, y)
        z0, z1 = (a-u)/D, (b-u)/D
        p = int(h*z0)
        assert p == int(h*z1)
        q = pow(-p, -1, h)
        c = (1+q*p)//h
        L0, L1 = c-q*z1, c-q*z0
        w0, w1 = D*L0/(4*b), D*L1/(4*a)
        assert F(1, 2) < w0 < w1 < 1
        A0, A1 = 1/(h*z1-p+L1), 1/(h*z0-p+L0)
        B0, B1 = 1/(h*z1-p), 1/(h*z0-p)
        r0 = h*B0-A1*B1*(2-1/w1)
        r1 = h*B1-A0*B0*(2-1/w0)
        assert abs(10**6*r0-expected) < F(1, 2)
        assert abs(10**6*r1-expected) < F(1, 2)
    print("Seven right limits certified to six decimal places")


if __name__ == "__main__":
    total = count = checks = 0
    for z in [F(i, 19) for i in (3, 5, 7, 8, 11, 13, 16, 18)]:
        found = {(F(0), F(1))}
        for b in range(1, 6):
            for subset in combinations([F(j, 9) for j in range(1, 9)], b-1):
                tests, vals = vertices(z, (F(0),)+subset)
                total += tests
                count += len(vals)
                found.update(vals)
        checks += verify(z, found)
    print(total, "systems,", count, "positive vertices,", checks, "curve checks")
    table()
