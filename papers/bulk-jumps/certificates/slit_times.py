"""Finite checks for SlitTimes and NullLevels. No equilibrium inferred."""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def slopes():
    # Represent r + s sqrt(13).
    def add(z, w):
        return z[0] + w[0], z[1] + w[1]

    def mul(z, w):
        a, b = z
        c, d = w
        return a*c+13*b*d, a*d+b*c

    a, h = (F(-1, 6), F(1, 6)), (F(7, 6), F(-1, 6))
    e = add((1, 0), mul(h, h))
    assert mul((7, 0), mul(a, a)) == e
    # 2c^2+2c=E-1 for c=(sqrt(2E-1)-1)/2, hence c^2+(1+c)^2=E.
    # Rational enclosure of c.
    q = 10**12
    l = F(isqrt(13*q*q), q)
    u = l + F(1, q)
    low, high = e[0] + u*e[1], e[0] + l*e[1]
    assert e[1] < 0 and F(132006, 100000) < low < high < F(132007, 100000)
    assert (2*F(1403371, 10**7)+1)**2 < 2*low-1
    assert 2*high-1 < (2*F(1403372, 10**7)+1)**2


def cross_parity():
    # A long step has half-grid indices 0 and 2. The paired short step
    # has indices -1 and 1. Compare the cross product of their endpoints.
    for d in range(1, 16):
        ends = [-1, 1] if d % 2 else [0, 2]
        paths = [(x, x+sum(signs)) for signs in product((-1, 1), repeat=d)
                 for x in (0, 2)]
        assert all((x, y) in paths for x in (0, 2) for y in ends) == (d >= 2)
    # Quantified clipping. A prior or later interval may overlap by eps.
    for lo, hi in product(range(-1, 12), repeat=2):
        if lo > hi:
            continue
        for a, b in product((-1, 0, 1), (9, 10, 11)):
            if hi <= a+1 or lo >= b-1:
                assert hi-lo <= 3


def moving_example(m=112, k=13):
    """Seven alternating long jumps but only one on each intervening short."""
    assert 7*k+6 < m
    rows = []
    for t in range(k+1):
        b = 7*t
        rows.append({i: int(i//2 <= b or i//2-b in (2, 4, 6))
                     for i in range(0, 2*m+1, 2)})
        if t < k:
            rows.append({i: int(i <= 2*b+13) for i in range(1, 2*m, 2)})
    times = {}
    for j, row in enumerate(rows):
        jumps = [i for i in row if i+2 in row and row[i] != row[i+2]]
        assert len(jumps) == (1 if j % 2 else 7)
        if not j % 2:
            for i in jumps:
                assert i not in times
                times[i] = j
        if j:
            prev = rows[j-1]
            assert all(row[i] >= prev.get(i+s, 0)
                       for i in row for s in (-1, 1))
    for j in range(1, 2*k, 2):
        row = rows[j]
        for i in row:
            if i+2 in row and row[i] != row[i+2]:
                assert abs(j-times[i+1]) == 1


if __name__ == "__main__":
    slopes()
    cross_parity()
    moving_example()
    print("OK: exact E7, paired slits, clipping, 7-to-1 cone example")
