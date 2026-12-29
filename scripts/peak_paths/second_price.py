"""Exact tests of the two scales and signed force probe in SecondPrice.

A synthetic three-event table. The active circle has a continuum of
maximizers. One multiplier can charge the moving rows, even with a coefficient
on the scale of the short event, but such a multiplier need not obey the normal inequality.
"""

from fractions import Fraction as F
from itertools import product
from math import gcd

assert __debug__


def fees(x, y, z, t):
    return x*x, y*y, z*z, (1-z)**2, t*t, (1-t)**2, F(1)


def ordinary(f):
    return min(f[6], f[0]+f[1]), min(f[2:4]), min(f[4:6])


def check(s, p, r):
    k = s*s
    weights = (1-F(1, s)-F(1, k), F(1, s), F(1, k))
    h = F(1, 2)
    b0, b1 = F(1), h*h
    q = F(3, 4)
    d = weights[0]*b0 + weights[1]*b1 + q/k
    # Rational parametrization of the circle. Its first and second
    # derivatives under unit angular motion are (-y,x) and (-x,-y).
    x, y = F(r*r-p*p, r*r+p*p), F(2*r*p, r*r+p*p)
    assert x*x+y*y == 1 and x*(-y)+y*x == 0
    u = (x, y, h, h)
    eps = F(1, k*k)
    uk = (x*(1-eps), y*(1-eps), h-eps, h-eps)

    def values(f):
        g = ordinary(f)
        raw = sum(a*b for a, b in zip(weights, g))
        correction = min(3*h*f[6]-g[0], q*f[6]-g[2])
        return raw, correction, raw+correction/k

    def choices(f):
        # Two alternatives with different amounts r_j removed.
        for i, j, l in product((0, 1), repeat=3):
            a = f[0]+f[1] if i else f[6]
            b, c = f[2+j], f[4+l]
            base = weights[0]*a+weights[1]*b+weights[2]*c
            yield base+(3*h*f[6]-a)/k, (weights[0]-F(1, k))*i
            yield base+(q*f[6]-c)/k, weights[0]*i

    assert values(fees(*u))[2] == d
    f = fees(*uk)
    assert F(0) < d-values(f)[2] < 3*eps
    t0 = min(F(1, 5), (1-x)/2, (1-y)/2)
    assert uk[0]+t0*x < 1 and uk[1]+t0*y < 1
    star = min(x*x, y*y)/2
    probe = (f[0]+t0*(2*x*uk[0]-star), f[1]+t0*(2*y*uk[1]-star), *f[2:])
    for data in (f, fees(*u), probe):
        assert min(t for t, _ in choices(data)) == values(data)[2]
    assert values(probe)[2] >= d-3*eps
    # Check the exact probe inequality for every test and every mixture
    # of two tests with small rational coefficients.
    tests = list(zip(choices(f), choices(probe)))
    count = near = 0
    for ((cost1, a1), (probe1, _)), ((cost2, a2), (probe2, _)) in product(tests, repeat=2):
        for m in (h, eps, F(1, k), F(0)):
            cost = m*cost1+(1-m)*cost2
            cost_probe = m*probe1+(1-m)*probe2
            weight = m*a1+(1-m)*a2
            change = t0*weight*(2*x*uk[0]+2*y*uk[1])
            assert cost_probe == cost+change-2*t0*star*weight
            if cost <= d+4*eps and change <= 4*eps:
                assert 2*t0*star*weight <= 11*eps
                near += 1
            count += 1
    return count, near


if __name__ == "__main__":
    cases = [check(s, p, r) for r in range(2, 10) for p in range(1, r)
             if gcd(p, r) == 1 for s in (4, 9, 38)]
    print("tables, probes, near-normal:", len(cases),
          sum(t for t, _ in cases), sum(n for _, n in cases))
