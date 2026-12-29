"""Exact checks of the signed level moves used in FaceMotion.

All comparisons on unit, double and two-variable signed rows must
move monotonically from the first integer tuple to the second one.
Also check the common rotation lift on actual Pell grids.
"""

from itertools import product
from math import gcd

assert __debug__


def rows(n):
    for i in range(n):
        yield i, i, 0
        yield i, i, 1
        for j in range(i):
            yield i, j, 1
            yield i, j, -1


def dot(row, w):
    i, j, sign = row
    return w[i]+sign*w[j]


def levels(w):
    previous = 0
    for d in sorted({abs(x) for x in w if x}):
        yield d-previous, tuple((x >= d)-(x <= -d) for x in w)
        previous = d


def test_levels(n=4):
    count = layers = tests = 0
    comparisons = tuple(rows(n))
    for w in product(range(-5, 6), repeat=n):
        count += 1
        steps = tuple(levels(w))
        layers += len(steps)
        assert all(sum(t*v[i] for t, v in steps) == x for i, x in enumerate(w))
        for row in comparisons:
            value = dot(row, w)
            assert sum(t*abs(dot(row, v)) for t, v in steps) == abs(value)
            tests += 1
    print("tuples, nonempty layers, signed comparisons:", count, layers, tests)


def test_returns(n=4):
    grids = lifts = pinned = 0
    for b, h in ((61, 36), (5, 4), (19, 12), (47, 28)):
        assert gcd(b, h) == 1 and h % 4 == 0
        M, k = b, h
        for exponent in range(1, 16):
            M, k = 2*M+3*k, M+2*k
            if exponent < 6:
                continue
            N = 2*M*k
            T = 2*k*pow(k, -1, M)-1
            assert T*T % N == 1
            # A convergent of the actual rational rotation with
            # denominator at least the illustrative k^(1/3).
            a, b0 = T, N
            m0, m, Q0, Q = 0, 1, 1, 0
            while b0 and Q**3 < k:
                r, rem = divmod(a, b0)
                m0, m = m, r*m+m0
                Q0, Q = Q, r*Q+Q0
                a, b0 = b0, rem
            residual = T*Q-m*N
            assert abs(residual)*Q <= N
            grids += 1
            for v in product((-1, 0, 1), repeat=n):
                changes = tuple((T*Q-m*N)*x for x in v)
                for row in rows(n):
                    lift = dot(row, changes)
                    value = dot(row, v)
                    assert lift == residual*value
                    assert (lift-T*Q*value) % N == 0
                    assert abs(lift)*Q <= 2*N
                    lifts += 1
                    if not value:
                        assert lift == 0
                        pinned += 1
    print("grids, lifted comparisons, vanishing comparisons:", grids, lifts, pinned)


if __name__ == "__main__":
    test_levels()
    test_returns()
