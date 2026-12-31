"""Finite checks for NineGrids and the signs and scalings in ChainComparison.

Only the colour claims use exhaustive finite verification. Arithmetic and
the model derivative identities are regression tests, not bounds on n.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd

nine = range(9)
triples = list(combinations(nine, 3))
spaced = [t for t in triples if t[0] + t[2] == 2 * t[1]]
assert (len(triples), len(spaced)) == (84, 16)
colors = list(product(range(2), repeat=9))
assert len(colors) == 512
masks = [[t for t in spaced if len({a[i] for i in t}) == 1] for a in colors]
assert all(masks)
assert max(sum(a) for a, hits in zip(colors, masks)
           if all(not a[t[0]] for t in hits)) == 5
assert min(comb(i, 3) + comb(9-i, 3) for i in range(10)) == 14
assert all(max(a.count(c) for c in range(4)) >= 3
           for a in product(range(4), repeat=9))


def move(point, A, sign):
    m, k = point
    return (A*m + sign*3*k, A*k + sign*4*m)


def norm(point):
    m, k = point
    return 4*m*m-3*k*k


def check(A, b, Q):
    assert gcd(A*A-12, Q) == 1
    seed = (97, 112)
    points = []
    for j in nine:
        p = seed
        for sign in [-1]*(b*(8-j)) + [1]*(b*j):
            p = move(p, A, sign)
        assert norm(p) == norm(seed)*(A*A-12)**(8*b)
        assert all((x-y) % Q == 0 for x, y in zip(p, seed))
        points.append(p)
    trace = F(2*(A*A+12), A*A-12)
    u, v = 2, trace
    for _ in range(b):
        u, v = v, trace*v-u
    c = [F(0), F(1)]
    for _ in range(7):
        c.append(u*c[-1]-c[-2])
    for i, j, k in triples:
        left, right = c[k-j]/c[k-i], c[j-i]/c[k-i]
        assert left > 0 and right > 0
        assert (left == right) == ((i,j,k) in spaced)
        for x, y, z in zip(points[i], points[j], points[k]):
            assert left*x+right*z == y
        # Derivatives proportional to m, equivalently ell/p=m times
        # a common factor, vanish in every residual.
        ell = [F(points[t][0])-F(t+1, 10**8) for t in (i,j,k)]
        speed = [F(points[t][0], 123456) for t in (i,j,k)]
        p = [length/v for length, v in zip(ell, speed)]
        assert left*ell[0]/p[0]+right*ell[2]/p[2]-ell[1]/p[1] == 0


for a in (17, 40, 137):
    check(a, 1, 1)
check(19, 2, 2)
check(25, 6, 3)
print('PASS: 512 two-colour, 4^9 four-colour, 5 x 84 exact two-axis identities')
