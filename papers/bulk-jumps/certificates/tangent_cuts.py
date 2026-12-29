"""Finite checks for TangentCuts. No claim about global geometric hypotheses."""
from fractions import Fraction as Q
from itertools import product


def exponents():
    # Logarithms (base m) of the scales, ignoring absolute constants and log losses.
    for d in (Q(0), Q(1, 40)):
        for r in ((d - 1) / 4, Q(0)):
            a = r * Q(2, 3)
            total = d - 1 - 2 * r - a
            assert total <= 2 * a
            assert total - a <= a
            assert 3 * a == 2 * r
            assert 2 * d - 1 - 5 * a <= -Q(1, 6) + Q(7, 6) * d < 0
            assert -4 * a <= -3 * r
            for H in (2 * a, r):
                W = r + Q(3, 4) * (r - H)
                assert W - a <= r / 12
                assert H - W == Q(7, 4) * (H - r)
                assert H + W == 2 * r + (H - r) / 4
                assert -H - 2 * W == -3 * r + (H - r) / 2
                assert 2 * (d - H) - 1 - W <= (-7 + 55 * d) / 48 < 0
        r = (d - 1) / 4
        assert d - 2 - 3 * r == (d - 5) / 4


def escape():
    # Model one-dimensional projection of excursions. Positive height is
    # possible only in a disk. The same disk can be revisited.
    disks = [(0, 1), (3, 2), (-4, 1)]
    steps = list(product((-1, 0, 1), (-1, 0, 1)))
    n = repeat = 0
    for path in product(steps, repeat=5):
        x = y = 0
        labels = []
        points = [(x, y)]
        for dx, dy in path:
            xx, yy = x + dx, y + dy
            if dy >= 0:
                label = next((i for i, (u, b) in enumerate(disks)
                              if max(abs(x-u), abs(xx-u), abs(y), abs(yy)) <= b), None)
                if label is None:
                    break
            else:
                label = None
            labels.append(label)
            x, y = xx, yy
            points.append((x, y))
        else:
            if y <= 0:
                continue
            j = 0
            cost = 0
            seen = set()
            while j < len(labels):
                label = labels[j]
                if label is None:
                    j += 1
                    cost += 1
                else:
                    assert label not in seen
                    seen.add(label)
                    end = len(labels) - labels[::-1].index(label)
                    repeat += int(end > j + 1)
                    cost += abs(points[end][0] - points[j][0])
                    j = end
            mass = sum(disks[i][1] for i in seen)
            assert mass and cost <= 4 * mass
            assert all(abs(x - disks[i][0]) <= 5 * mass for i in seen)
            n += 1
    assert n and repeat
    return n, repeat


def recursion():
    n = 0
    for A, increment, end in product(range(5), repeat=3):
        for theta in (Q(0), Q(1, 20), Q(1, 4), Q(1, 2)):
            z = Q(end)
            for k in range(1, 13):
                z = A + increment + theta * max(A, z)
                assert z <= (1 + 2 * theta) * A + 2 * increment + theta**k * end
                n += 1
    return n


if __name__ == "__main__":
    exponents()
    n, repeat = escape()
    print(f"TangentCuts powers OK, {n} excursions, {repeat} repeated visits, "
          f"{recursion()} propagation checks.")
