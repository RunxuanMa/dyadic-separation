"""Exact local checks for SquareTail (5), before path averaging.

Use the raw signs in the balance differences, not a summation-by-parts
implementation of (6).  A layer can aggregate consecutive horizontal
steps, which only reduces the sum of the r^2/h charges.
"""
from itertools import product
from math import lcm
from fractions import Fraction


def check(scale=6, steps=4):
    den = lcm(1, *range(1, scale + 1))
    counts = [0] * 5

    def increments(drops, slack, rho=0):
        if not drops:
            yield (slack - rho,)
            return
        for peak in range(max(rho, drops[0]), slack + 1):
            for rest in increments(drops[1:], slack, peak - drops[0]):
                yield (peak - rho, *rest)

    for du in product(range(-2, 3), repeat=steps):
        u = [0]
        for delta in du:
            u.append(u[-1] + delta)
        c = max(u[-1], 0)
        dist = [c - v for v in u]
        r = [max(z, 0) for z in dist]
        variation = sum(map(abs, du))
        for eps in product((-1, 1), repeat=steps):
            drops = tuple(abs(a) + a * b for a, b in zip(du, eps))
            for e in range(max(drops), scale - variation + abs(u[-1]) + 1):
                for heights in increments(drops, e):
                    score = sum(heights)
                    charge = sum(a*a * (den//h)
                                 for a, h in zip(r, heights) if h > 0)
                    drift = sum(a*h for a, h in zip(r, heights))
                    for start, end in product((-1, 1), repeat=2):
                        signs = (start, *eps, end)
                        dq = tuple(a-b for a, b in zip(signs, signs[1:]))
                        twice_z = 2*sum(a*b for a, b in zip(dq, dist)) + score
                        moment = sum(a*b*b for a, b in zip(dq, r)) + drift
                        # Z, e, r^2/h have units 1/scale, A has 1/scale^2.
                        assert den*(2*twice_z - e) + 4*charge >= 0
                        assert den*(moment + scale*e) + scale*charge >= 0
                        counts[0] += 1
                        counts[1] += twice_z < 0
                        counts[2] += moment < -scale*e
                        counts[3] += (any(a < 0 for a in dist) and score > 0)
                        counts[4] += (max(heights) < e and score > e)
    assert all(counts)
    print("paths, Z' < 0, A' < -e, overshoot, repeated use", counts)


if __name__ == "__main__":
    # beta L <= .51/(2 sqrt(3)) < .15.  exp(.15) <= 1/(1-.15).
    assert Fraction(51, 100)**2 < 12 * Fraction(15, 100)**2
    assert Fraction(1, 1) / (1-Fraction(15, 100)) < Fraction(5, 4)
    check()
