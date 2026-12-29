"""Trace and power checks for InversePopulations and ResetBands.

No feasible packings are inferred from the scalar example.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def positive_power(q, exponent):
    if exponent.denominator == 1:
        return q ** int(exponent)
    assert exponent.denominator == 2
    root = Q(isqrt(q.numerator), isqrt(q.denominator))
    assert root * root == q
    return root ** exponent.numerator


def verify_segment(d, p):
    a = positive_power(d, p - 1)
    da, dd = positive_power(a, p), positive_power(d, p)
    k = (dd - da) / (d - a)
    assert a <= k <= p * a
    curvature = a / (4 * d)
    assert 0 < 3 * a / 4 <= k - (d - a) * curvature
    assert k + (d - a) * curvature <= (p + Q(1, 4)) * a < 3 * d / 4
    for i in range(17):
        x = (a * (16 - i) + d * i) / 16
        value = da + k * (x - a) + curvature * (x - a) * (d - x)
        assert value**2 >= x ** int(2*p)
        assert value <= (1 + p + Q(1, 4)) * x**2
        if i in (0, 16):
            assert value**2 == x ** int(2*p)


def check_traces():
    checks = 0
    for interior in product(range(5), repeat=7):
        e = (-1,) + interior + (6,)
        for y in range(5):
            left = next(i for i, val in enumerate(e) if val >= y)
            right = next(i for i, val in enumerate(e) if val > y)
            assert left <= right and e[left-1] < y <= e[left]
            assert max(e[:right]) <= y < e[right]
            checks += 1
    return checks


if __name__ == "__main__":
    for power in (Q(3), Q(9, 2)):
        for j in range(1, 33):
            verify_segment(Q(1, 8) ** (4*j), power)
    print("64 exact scalar arcs and", check_traces(), "threshold trace cases passed")
