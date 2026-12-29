"""Rational checks on the routes used near a vertical wall in WingBudget."""
from fractions import Fraction as F
from collections import Counter


def route(d, x0, x, r):
    z = (d-x-x0)/2
    if z <= 0:
        return 0, (-(x0+z), x+z)
    p, q = x+z, x0+z
    if 4*x >= d:
        b = z+r*x
        return 1, (b, -q, p-b)
    if 4*x0 >= d:
        b = z+r*x0
        return 2, (-(q-b), p, -b)
    b = r*z
    return 3, (-x0, b, -b, z-b, b-z, x)


def check():
    counts = Counter()
    for d0 in range(1, 24):
        d = F(d0)
        for x0 in map(F, range(2*d0+1)):
            for x in map(F, range(2*d0+1)):
                if abs(x-x0) > d:
                    continue
                times = []
                for r in (F(0), F(1, 3), F(1, 2), F(1)):
                    key, steps = route(d, x0, x, r)
                    pos, t, turns = x0, F(0), []
                    for i, h in enumerate(steps):
                        pos += h
                        t += abs(h)
                        assert 0 <= pos <= 3*d
                        if (key == 1 and i == 0) or (key == 2 and i == 1) or (key == 3 and i in (1, 3)):
                            turns.append(t)
                    assert pos == x and t == d
                    times.append(turns)
                for a, b in zip(times[0], times[-1]):
                    assert 4*abs(a-b) >= d
                counts[key] += 1
    assert len(counts) == 4
    print("endpoints by case", sorted(counts.items()), "total", sum(counts.values()))


if __name__ == "__main__":
    check()
