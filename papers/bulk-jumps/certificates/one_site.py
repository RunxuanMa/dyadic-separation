"""Exact one-site exclusions for the D=23 four-peak level."""

from signed import s, field, mod1
from copied_phase import L, lo, hi, bands, cuts, check

assert __debug__
d = 2 - s
R = (s - 1) / 2
rho = 1 - 2 * d
w = d * d
e = 1 - 4 * L
z = 1 - L
C = 2 * e * d
low = field(".4")
mid = field(".40001")
high = field(".68")
gap = field(".002")
order = 48
assert 0 < C < field(".045")
assert 2 * e * (2 * high - 1) > C
assert (L + low * e) / 2 < field(".1315") < field(".132")
assert field(".5") - L - field(".1149") < field(".1561") < (L + e) / 2
assert lo < (L + e * R) / 2 < field(".131") < hi
assert field(".132") < (L + e * (1 - R)) / 2 < field(".1561")


def F(x):
    assert 0 < x < 1 and x != d and x != 2 * d
    return w - 4 * x + 2 * int(x > d) + int(x > 2 * d)


def v(x):
    f = lambda y: mod1(y) - field(".5")
    return f(x) + 2 * f(x + z) + f(x + 2 * z)


def induce():
    # Check both choices of position and all breaks of all the summands.
    for i in range(2):
        s0 = (2 * i + 1) * z
        H = lambda x: 4 * e * x * x - (2 + 4 * i) * e * x
        dots = {field(0), d, 2 * d, field(1)}
        for j in range(28):
            for t in (0, e):
                q = mod1(s0 + j * z - t) / e
                if 0 < q < 1:
                    dots.add(q)
        for j in range(1, 14):
            for t in (0, e):
                q = mod1(2 * j * z + t) / e
                if 0 < q < 1:
                    dots.add(q)
        pts = sorted(dots)
        for a, b in zip(pts, pts[1:]):
            for x in [(2 * a + b) / 3, (a + 2 * b) / 3]:
                x0 = s0 - e * x
                y = mod1(x + rho)
                n = 11 if x < 2 * d else 13
                assert all(mod1(2 * j * z - e * x) < 1 - e for j in range(1, n))
                assert mod1(2 * n * z - e * x) == 1 - e * y
                assert sum(v(x0 + 2 * j * z) for j in range(n)) == F(x) + H(y) - H(x)
                if not i:
                    assert v(x0) == 2 * e * (1 - 2 * x)
        print("Return map", i, len(pts) - 1, "cells")


def restricted():
    # Partition first, then intersect closed half-intervals using exact slopes.
    step = {j: mod1(j * rho) for j in range(-order, order + 1)}
    br = {mod1(c - t) for t in step.values() for c in (0, d, 2 * d, mid)}
    count = tests = 0
    used = set()
    eps = field(".00001")
    for a, b in [(low, 1 - R - gap), (1 - R + gap, high)]:
        pts = sorted({a, b} | {q for q in br if a < q < b})
        for left, right in zip(pts, pts[1:]):
            count += 1
            x = (left + right) / 2
            t = {j: mod1(x + u) for j, u in step.items()}
            cost = {0: field(0)}
            l, r = left, right
            for n in range(1, order + 1):
                for j in [n, -n]:
                    tests += 1
                    cost[j] = (
                        cost[j - 1] + F(t[j - 1]) if j > 0 else cost[j + 1] - F(t[j])
                    )
                    D = t[j] - x
                    value = cost[j] + D * (4 * e * (2 * x + D) - 2 * e)
                    if t[j] < mid:
                        value += C
                    slope = -4 * j + 8 * e * D
                    root = x - (value + eps) / slope
                    if slope > 0 and root > l:
                        l = root
                        used.add(j)
                    if slope < 0 and root < r:
                        r = root
                        used.add(j)
                if l > r:
                    break
            assert l > r, (l, r)
    print("Restricted minimizer", count, "cells", tests, "tests", sorted(used))


def high_cost_bands():
    for i, (a, b) in enumerate(bands):
        ends = sorted({a, b} | {t for t in cuts if a < t < b})
        bound = field([".187", ".339", ".0417", ".232"][i])
        assert min(check((x + y) / 2) for x, y in zip(ends, ends[1:])) > bound
        print("Original band", i, len(ends) - 1, "cells")


if __name__ == "__main__":
    induce()
    restricted()
    high_cost_bands()
