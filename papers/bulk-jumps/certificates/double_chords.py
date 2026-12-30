"""Exact finite checks for the two tilts, averaged signs, interpolation and scales.
These check individual inequalities only. Geometry is proved in the notes.
"""
from fractions import Fraction as F
from itertools import product


def check_slopes():
    # p1 = y+t*x, p2 = y+2t*x.  Check the matrix for
    # p1^2+p2^2 >= (y^2+t^2*x^2)/8 by an exact minor test.
    assert 5 - F(1, 8) > 0
    assert (5 - F(1, 8)) * (2 - F(1, 8)) > 3**2
    cases = 0
    for k in range(1, 18):
        t = F(1, 2**k)
        for j in range(-64, 65):
            a = F(j, 32)
            x, y = (1-a*a)/(1+a*a), 2*a/(1+a*a)
            assert x*x+y*y == 1
            for dx, dy in product((-t/16, t/16), repeat=2):
                u, v = x+dx, y+dy
                h = (v+t*u)**2 + (v+2*t*u)**2
                assert h >= t*(abs(y)+t)/64
                cases += 1
    return cases


def check_marking():
    # Two cuts in [-85,-70] and [-40,-25] in hundredths of b.
    # Check the loss at the two end steps, including edge overshoot.
    count = 0
    for y, z in product(range(-100, -19), repeat=2):
        lo, hi = min(y, z), max(y, z)
        lengths = [max(0, min(hi, b)-max(lo, a))
                   for a, b in [(-85, -70), (-40, -25)]]
        p = 1 - (1-F(lengths[0], 15))*(1-F(lengths[1], 15))
        assert p <= F(hi-lo, 15)
        count += 1
    assert -40 - (-70) == 30
    # Every sign pattern of six cuts of the indicator of a directed edge.
    for signs in product((-1, 0, 1), repeat=6):
        assert abs(sum(signs)) <= sum(a*a for a in signs)
    return count


def check_join():
    # Combinations of two equal-length vectors require an actual correction.
    count = 0
    for j in range(-8, 9):
        a = F(j, 512)
        u, v = (1-a*a)/(1+a*a), 2*a/(1+a*a)
        r = 2*abs(a)
        for k in range(17):
            s = F(k, 16)
            w = 1-s
            x, y = s+w*u, w*v
            squared = x*x+y*y
            assert squared == 1 - s*w*((1-u)**2+v*v)
            if 0 < s < 1 and a:
                assert squared < 1
            for q in range(k+1):
                delta = s-F(q, 16)
                b = 8*r*r
                for m in (1, 8, 64, 1024):
                    # After the scaling, the last term in JoinExterior (4)
                    # has norm <= delta*(r+m*b).  Check worst loss in the
                    # reverse direction, using |x|+|y| <= 2.
                    length = (x+b*s)**2+y*y
                    assert length >= 1
                    assert abs(x+b*s)+abs(y) <= 2
                    assert (length - 4*delta*(r+m*b)
                            + 32*delta*(r+m*r*r)) >= 1
                    count += 1
    return count


def check_powers():
    # Exponents in m; b=m^{-a}, d=m^v.  Fixed factors absorbed.
    count = 0
    for i in range(26):
        v = F(i, 1000)
        for j in range(1001-i):
            a = F(j, 1000)
            r = max(-a/2, (v+a-1)/2)
            cost = max(4*r+a, 3*v+2*r-1+2*a)
            P = max(0, 4*v-2+3*a)
            assert cost <= P
            A = 2*v+r+a
            assert P <= A
            if a <= (2-4*v)/3:
                assert P == 0
            count += 1
    assert 2*F(2, 3) > 1
    return count


if __name__ == '__main__':
    for check in (check_slopes, check_marking, check_join, check_powers):
        print(check.__name__, check())
