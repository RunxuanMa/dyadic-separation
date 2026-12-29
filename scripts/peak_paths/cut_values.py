"""Small exact examples for CutValues, separate from the packing proof.

Each event offers the two cuts (K +/- (ax+by-c))^2 - K^2.
On each side of a tie the winning cut is a fixed convex quadratic.
A maximum on the square or its price section is at an arrangement
vertex. Enumerate these with fractions and compare to a direct grid.
"""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

assert __debug__

K = 12
CUTS = ((3, 0, 1), (4, 0, 3), (0, 3, 1), (0, 4, 3),
        (3, 3, 4), (2, -2, 1), (1, 3, 2), (-4, 1, -2))
SIDES = ((1, 0, 0), (1, 0, 1), (0, 1, 0), (0, 1, 1))


def value(p):
    x, y = p
    return tuple((K - abs(a*x + b*y - c))**2 - K*K for a, b, c in CUTS)


def direct(p):
    x, y = p
    return tuple(min((K + s*(a*x + b*y - c))**2 - K*K for s in (-1, 1))
                 for a, b, c in CUTS)


def price(p, bound):
    a, b, c = bound
    return a*p[0] + b*p[1] - c


def points(bound):
    lines = SIDES + CUTS + (bound,)
    out = set()
    for (a, b, c), (r, s, t) in combinations(lines, 2):
        if (det := a*s-b*r):
            p = (F(c*s-b*t, det), F(a*t-c*r, det))
            if all(0 <= x <= 1 for x in p) and price(p, bound) <= 0:
                out.add(p)
    return out


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def trial():
    rng = Random(69001)
    free = (0, 0, 0)
    vertices = points(free)
    vectors = {p: value(p) for p in vertices}
    grid = [(F(x, 20), F(y, 20)) for x in range(21) for y in range(21)]
    vals = {p: direct(p) for p in grid}
    assert all(value(p) == vals[p] for p in grid)
    for p in vertices:
        assert vectors[p] == direct(p)
    winners, restricted = set(), set()
    regular_checks = capped_checks = 0
    for i in range(120):
        weights = [rng.randrange(1, 50) for _ in CUTS]
        if i < len(CUTS):
            weights[i] = 10000
        top = max(dot(weights, v) for v in vectors.values())
        winners.update(v for v in vectors.values() if dot(weights, v) == top)
        a, b = rng.randrange(1, 10), rng.randrange(1, 10)
        bound = (a, b, F(rng.randrange(1, 10*(a+b)), 10))
        section = points(bound)
        assert all(p in vertices or price(p, bound) == 0 for p in section)
        scores = {p: dot(weights, value(p)) for p in section}
        cap = max(scores.values())
        assert cap <= top
        for p in section - vertices:
            if scores[p] == cap:
                restricted.add(p)
                # Price-active solutions outside the finite list
                # lie on fixed tie lines or boundary lines.
                assert any(price(p, row) == 0 for row in SIDES + CUTS)
        for p, v in vals.items():
            test = dot(weights, v)
            assert test <= top
            regular_checks += 1
            if price(p, bound) <= 0:
                assert test <= cap
                capped_checks += 1
    print("vertices, winning vectors, new section winners:",
          len(vertices), len(winners), len(restricted))
    print("grid comparisons, price-restricted comparisons:",
          regular_checks, capped_checks)


if __name__ == "__main__":
    trial()
