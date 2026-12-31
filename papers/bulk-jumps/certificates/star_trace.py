
"""Finite checks for StarTrace and StarMarks, in integer coordinates.

An elementary stress is a straight line or a balanced triple of rays.
The tests check the constants and signs, not the passage to weak limits.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

# (X,Y) means (X/2, alpha*Y) in the plane.
D = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))
# e dot (sqrt(3) u, v) / alpha.
R = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


def check_stars():
    count = 0
    for c in product(range(5), repeat=6):
        if any(sum(c[j]*D[j][k] for j in range(6)) for k in (0, 1)):
            continue
        count += 1
        for j in range(6):
            w = c[j:] + c[:j]
            assert w[1]+w[2] == w[4]+w[5]
            # 2 alpha / sqrt(3) = 1.
            assert abs(w[0]-w[3]) <= w[1]+w[2]
            for u, v in ((1, 0), (0, 1)):
                assert sum(a*(r*u+t*v) for a, (r, t) in zip(w, R)) == 0
    return count


def make_stress(rng):
    for _ in range(18):
        x, y = rng.randint(-25, 25), rng.randint(-12, 12)
        j = rng.randrange(6)
        c = rng.randint(1, 6)
        for k in range(0, 6, rng.choice((2, 3))):
            yield (x, y, *D[(j+k) % 6], c)


def normal_zero(stress):
    # At the vertex itself count only the upper rays.
    for x, y, a, b, c in stress:
        if b and (y*b < 0 or (y == 0 and b > 0)):
            yield x-a*y*b, c


def x_flux(stress, X, H):
    # Read tent profile at a transverse cut. No vertex is on the cut.
    total = F(0)
    for x, y, a, b, c in stress:
        t = (X-x)/a
        if t > 0:
            total += F(c*abs(a), 2)*max(0, 1-abs(y+b*t)/H)
    return total


def check_rectangle(rng):
    stress = list(make_stress(rng))
    H = rng.randrange(1, 7)
    a, b = sorted(rng.sample(range(-22, 23), 2))
    A, B = F(2*a+1, 2), F(2*b+1, 2)
    # In these coordinates h/s = H/2 so the enlargement in X is H.
    budget = sum(c for x, c in normal_zero(stress) if A-H <= x <= B+H)
    # Every kink of a slanted ray against a tent is integral in X.
    samples = [A, *map(F, range(a+1, b+1)), B]
    # Tent flux is continuous at each balanced junction. To avoid
    # assigning a value to a ray at its origin, use a one-sided sample.
    values = [x_flux(stress, x+F(1, 100) if x.denominator == 1 else x, H)
              for x in samples]
    assert sum(abs(x-y) for x, y in zip(values, values[1:])) <= budget


def check_mark():
    # D F_id = p + z, |z| <= 2B for Lambda = 1, B = 1.
    # F_h, F_(id-h) each have derivative at least -p-4B.
    for p, z in product((0, 2), (-2, 2)):
        lower = -p-4
        upper = p+z-lower
        assert upper >= lower
        assert upper-lower <= 16
    # Limiting marks from the three nonzero rays in LoadedGap.
    # W, NE, SE in outward coordinates.  u,v are in units of tau.
    for j, (u, v) in ((3, (0, 0)), (1, (1, -1)), (5, (1, 1))):
        assert R[j][0]*u + R[j][1]*v == 0


if __name__ == "__main__":
    n = check_stars()
    rng = Random(82104)
    for _ in range(500):
        check_rectangle(rng)
    check_mark()
    print(n, "balanced integer stars, 500 strip tests and mark bounds OK")
