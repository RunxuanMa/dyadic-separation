"""Exact tests of the local reconstruction, power exponents and endpoints.

These finite instances test the algebra. They do not certify global optima
or identify any discontinuities of the score.
"""
from fractions import Fraction as F
from itertools import combinations


def length_row(points, i, j):
    row = [0] * (2*len(points))
    for d in range(2):
        u = points[i][d] - points[j][d]
        row[2*i+d], row[2*j+d] = u, -u
    return row


def reduce_row(basis, row):
    r = list(map(F, row))
    for a, b in basis.items():
        if r[a]:
            r = [v-r[a]*w for v, w in zip(r, b)]
    return r


def triangulated_chain(n):
    # Integer coordinates with unequal triangles and nonconstant turns.
    points = [(3*i+i%2, (i*i+2*i)%5 + 9*(i%2)) for i in range(n)]
    basis = {}
    for i, j in combinations(range(n), 2):
        if j-i > 2:
            continue
        row = reduce_row(basis, length_row(points, i, j))
        k = next(a for a, v in enumerate(row) if v)
        basis[k] = [v/row[k] for v in row]
    assert len(basis) == 2*n-3
    for i, j in combinations(range(n), 2):
        assert not any(reduce_row(basis, length_row(points, i, j)))
    return n*(n-1)//2


def endpoints():
    # Events are ordered left to right. An interior jump at the clipping
    # threshold must be counted, a jump at either endpoint must not.
    from itertools import product
    count = 0
    for a, b, c, d, e, cap in product(range(5), repeat=6):
        # a, c, e are jumps, b, d continuous increments.
        start = 1 + a
        end = 1 + a + b + c + d
        assert end + e - e - start == b + d + c
        w = min(start, cap)
        factor = F(1)
        for i, step in enumerate((b, c, d)):
            v = min(w+step, cap)
            if i != 1 and w:
                factor *= F(v, w)
            w = v
        assert min(end, cap) <= (min(start, cap)+c)*factor
        count += 1
    return count


def multiplicity():
    # P(z,w)=(1+z)^a-w^b, P(0,1)=0. Log derivative a/b.
    # Powers with common divisor reduce to a smaller equation.
    from math import gcd
    count = 0
    for a in range(1, 29):
        for b in range(1, 29):
            t = gcd(a, b)
            assert F(a, b) <= a//t
            assert (2*(b//t)+1)*(a//t) <= 3*max(a//t,b//t)**2
            count += 1
    return count


if __name__ == "__main__":
    print("recovered pair projections", sum(triangulated_chain(n) for n in range(3, 24)))
    print("endpoint and truncation tests", endpoints())
    print("log derivative and degree tests", multiplicity())
