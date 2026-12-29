"""Exact tests for the extra imbalance and the fixed wall refill."""
from fractions import Fraction as F
from math import isqrt
from random import Random

from correction_profiles import find_cycle, moment

assert __debug__


def cancel(n, rng):
    # n fixed nonself pairs. Last entry is nonfixed near minus far.
    basis = [tuple(int(i == j) for j in range(n+1)) for i in range(n+1)]
    dummy = basis[-1]
    # Index columns separately in the list, since a real choice can have
    # precisely the same incidence column as the slack variable.
    vectors, values, costs = [], [], []

    def append(vec, amount):
        vectors.append(vec)
        values.append(F(amount))
        costs.append(rng.randint(0, 100))

    for _ in range(3):
        x = tuple(rng.randrange(-1, 2) for i in range(n+1))
        y = tuple(rng.randrange(-1, 2) for i in range(n+1))
        for v in (x, y, tuple(-a-b for a, b in zip(x, y))):
            append(v, 10**7+rng.randrange(7))
    append(tuple(-a for a in dummy), 10**7)
    append(dummy, 10**7)  # dummy
    costs[-1] = 0
    d = n + 1
    cols = {}
    for z, value in zip(vectors, values):
        cols[z] = cols.get(z, 0)+value
    start = cols.copy()
    b = moment(cols, d)
    exceptional = [-a for a in b]
    H = 1 + isqrt(max(sum(v*v for v in z) for z in cols))
    it = 0
    while (cycle := find_cycle(cols, d)) is not None:
        it += 1
        step = min(cols[z]/u for z, u in cycle.items())
        for z, u in cycle.items():
            cols[z] -= step*u
            if not cols[z]:
                del cols[z]
    new = [a * cols.get(z, 0)/start[z] for z, a in zip(vectors, values)]
    assert moment(cols, d) == b
    assert all(0 <= y <= x for x, y in zip(values, new))
    assert sum(new) <= d * H**d * sum(map(abs, b))
    real = [exceptional[i] + sum(z[i]*a for z, a in zip(vectors[:-1], new[:-1]))
            for i in range(d)]
    assert not any(real[:-1]) and real[-1] == -new[-1] <= 0
    # costs are excesses over refilling. Include a signed ordinary cost.
    g = [rng.randrange(-40, 41) for i in values]
    before = sum(v*(c+t) for v, c, t in zip(values[:-1], costs, g))
    after = sum(x*t + y*c for x, y, t, c in zip(values[:-1], new, g, costs))
    assert after <= before
    assert it > 0
    return it, int(new[-1] > 0), int(after < before)


def refill(rng):
    k = rng.randint(30, 1000)
    ticks = [0]
    for i in range(120):
        ticks.append(ticks[-1]+rng.choice([k, 2*k]))
    marks = [i*k+rng.randrange(2, k-1) for i in range(8, 93, 6)]
    first, last = marks[0]-5*k, marks[-1]+5*k
    slots = sorted(rng.randrange(12) for m in marks)
    cuts = [first]
    for i in range(11):
        lower = max([first]+[m for m, j in zip(marks, slots) if j <= i])
        upper = min([last]+[m for m, j in zip(marks, slots) if j > i])
        allowed = [w for w in ticks if lower < w < upper]
        chosen = max(allowed) if lower == first else min(allowed)
        assert min(abs(m-chosen) for m in marks) <= 2*k
        cuts.append(chosen)
    cuts.append(last)
    assert cuts == sorted(cuts)
    for m, j in zip(marks, slots):
        assert cuts[j] < m < cuts[j+1]
    return len(cuts)-2, len(marks)


if __name__ == "__main__":
    rng = Random(107)
    data = [cancel(n, rng) for n in range(4) for _ in range(30)]
    print("systems, cancellations, surviving slack, strict improvements:",
          len(data), *map(sum, zip(*data)))
    data = [refill(rng) for _ in range(1000)]
    print("tests, wall placements, marks:", len(data), *map(sum, zip(*data)))
