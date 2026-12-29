"""Rational exponent checks for TallCuts and BendingLoss.

All affine margins are checked at both endpoints of each interval.
The finite sequence checks use integer heights.
"""
from fractions import Fraction
from itertools import product


def exponent_checks():
    scale = 10_000
    def e(k):
        return Fraction(k, scale)

    nu, tau, eta, eps = map(e, (1650, 1, 10, 3))
    inner = [(2055, 2160, lambda u: (e(2400), nu + e(2400) + 2*u)),
             (2160, 2360, lambda u: (u, nu + 3*u)),
             (2360, 2590, lambda u: (u, nu + e(7080)))]
    values = []
    for low, high, formula in inner:
        for u in map(e, (low, high)):
            z, p = formula(u)
            w = min(e(2360), z) if low != 2055 else z
            ux = min(e(2360), u)
            assert p == nu + w + 2*ux
            assert 1 - 4*w >= e(400)
            assert 2*ux > w
            assert 2 - 4*w - p >= e(20)
            assert 3 - eta - 9*w - p >= e(20)
            assert 2 - 8*w >= e(800)
            assert 1 - z - 2*u > 0
            assert p - tau - 2*u > 0
            assert 1 - z < p - tau
            first = p - tau - z - 2*u
            second = (3*(p-tau) - 2-z-u)/2
            assert min(first, second) >= e(10) > eps
            values.append((first, second))
    assert min(y for _, y in values) == e(11)
    assert 2*(e(8730)-tau) - e(7410) == 1 + e(48)
    outer = [(0, 10, lambda u: nu),
             (10, 1160, lambda u: e(1550)+4*u),
             (1160, 1675, lambda u: e(1550)+4*u),
             (1675, 2055, lambda u: e(8250))]
    costs = []
    for low, high, formula in outer:
        for u in map(e, (low, high)):
            p = formula(u)
            assert 1 - 4*u >= e(1780)
            assert p - 4*u >= e(30)
            assert p - tau - 2*u - eta > 0
            if low >= 1160:
                costs.append(2*(p-tau)-eta-2*u)
            else:
                assert eta + 2*u <= e(2330)
    assert min(costs) == 1 + e(48)
    u = e(800)
    assert 2*(e(1550)+4*u-tau)-eta-2*u < e(7900)
    return min(y for _, y in values), min(costs)-1


def finite_checks():
    count = sharp = 0
    for h in product(range(-3, 4), repeat=6):
        b = [r-l for l, r in zip(h, h[1:])]
        tv = sum(abs(r-l) for l, r in zip(b, b[1:]))
        v = max(map(abs, b))
        distance = [abs((val+2) % 5 - 2) for val in h]
        height = max(distance)
        total = sum(distance)
        if height * len(h) > 2 * total:
            assert height**2 <= 4*v*total
        for a in (1, 2):
            t = [min(a, max(-a, val)) for val in h]
            work = sum(s*(r-l) for s, l, r in zip(b, t, t[1:]))
            kept = sum(s*s for s, l, r in zip(b, h, h[1:])
                       if abs(l) <= a and abs(r) <= a)
            assert kept <= work <= a*(2*v+tv)
            count += 1
            if kept == work == a*(2*v+tv) > 0:
                sharp += 1
    assert sharp
    return count, sharp


if __name__ == "__main__":
    print("minimum inner and outer savings", *exponent_checks())
    print("clipped sequences / sharp", *finite_checks())
