#!/usr/bin/env python3
"""Exact knot and endpoint certificate for WeightedSlots, with no dependencies."""
from fractions import Fraction as Q

C = Q(223, 200)
B = Q(13661, 10000)
X = (Q(0), Q(1, 3), Q(2, 3), Q(1))
Y = (Q(0), C / 3, 1 - C / 3, Q(1))
assert min(b - a for a, b in zip(Y, Y[1:])) == Q(77, 300)
assert 6 * Q(77, 300) > B


def interpolate(value, domain, target):
    for j in range(3):
        if domain[j] <= value <= domain[j + 1]:
            proportion = (value - domain[j]) / (domain[j + 1] - domain[j])
            return target[j] + proportion * (target[j + 1] - target[j])
    raise ValueError(value)


def cost(row):
    levels = [interpolate(t, X, Y) for t in (Q(0),) + row + (Q(1),)]
    return sum(max(0, a - b) for a, b in zip(levels, levels[1:]))


def fee(row):
    seq = (Q(0),) + row + (Q(1),)
    return (sum((a - b)**2 for a, b in zip(seq, seq[1:])) - 1) / 2


def bound(total):
    return 1 + (max(0, total - 1) / C)**2


def knot_rows(prefix=(), budget=Q(0)):
    assert cost(prefix) == budget
    yield prefix, budget, fee(prefix)
    for hi in range(1, 4):
        if prefix and prefix[-1] >= X[hi]:
            continue
        for lo in range(hi):
            price = budget + Y[hi] - Y[lo]
            if price <= B:
                yield from knot_rows(prefix + (X[hi], X[lo]), price)


def check():
    rows = list(knot_rows())
    best = {Q(0): Q(0)}
    for _ in range(5):
        for t, f in list(best.items()):
            for row, c, r in rows:
                if c + t <= B:
                    best[c + t] = max(best.get(c + t, Q(-100)), f + r)
    for t, f in best.items():
        assert f <= bound(t)
        # Strictly below budget one, one unit of fee is impossible.
        assert t >= 1 or f < 1

    print("knot rows", len(rows), "aggregate costs", len(best))
    for target in (Q(1), B):
        counts = 0
        top = max(r for c, r in best.items() if c <= target)
        # Generate the two knot strings separately. The last low on
        # the left may be above the first high on the right.
        for left, cl, _ in rows:
            for right, cr, _ in rows:
                if cl + cr >= target:
                    continue
                for t, f in best.items():
                    tail = target - cl - cr - t
                    if not 0 < tail < 1:
                        continue
                    for knot, level in zip(X, Y):
                        for sign in (-1, 1):
                            w = level + sign * tail
                            if not 0 < w < 1:
                                continue
                            u = interpolate(w, Y, X)
                            down = (u, knot) if sign == 1 else (knot, u)
                            if left and left[-1] >= down[0]:
                                continue
                            if right and down[1] >= right[0]:
                                continue
                            full = left + down + right
                            assert cost(full) + t == target
                            top = max(top, f + fee(full))
                            counts += 1
        print("budget", target, "insertions", counts, "maximum", top)
        assert top == bound(target)

    # Strict rational margins for the concentration and price tests.
    z = (B - 1) / C
    b = B - 1
    assert (Q(77, 100)**2) * (z + Q(1, 10)) >= z - Q(1, 10)
    assert 2 / b - Q(1, 10) / b**2 >= Q(1, 10) / z**2
    assert z**2 / (1 + z**2) < Q(974, 10000)
    lo, hi = Q(17320508, 10**7), Q(17320509, 10**7)
    assert lo**2 < 3 < hi**2
    d = 2 - hi
    r = (lo - 1) / 2
    assert 1 / (lo - 1) < B
    assert r - (2 - lo) > Q(974, 10000)
    assert 3 - 4 * (2 - lo) + 2 * (2 - lo)**2 > 2
    beta = (3 + lo) / 6
    alpha = 1 / (2 * hi)
    lower = beta * r + 2 * d * alpha * (r**2 + (r - Q(1, 4))**2)
    assert lower > Q(311, 1000)
    print("strict quantile and price margins verified")


if __name__ == "__main__":
    check()
