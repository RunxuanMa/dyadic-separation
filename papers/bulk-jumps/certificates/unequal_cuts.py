"""Test the signed moment comparison, in particular the order of the two cuts."""
from fractions import Fraction as F
from itertools import product
from random import Random


def test_sign():
    n = 0
    for u, v, mm, mp in product(range(4), range(4), range(-4, 5), range(-4, 5)):
        for c in (u, v, min(u, v), max(u, v)):
            low = -mm*(v-u)+mp*(v-c)-mm*(u-c)
            up = -mp*(v-u)+mp*(v-c)-mm*(u-c)
            assert low == (mp-mm)*(v-c)
            assert up == (mp-mm)*(u-c)
            assert max(low, up) >= 0
            n += 1
    return n


def test_means():
    # Use rational mass preserving transitions. The sign can change arbitrarily
    # on the central slice and can oscillate separately on each path elsewhere.
    rng = Random(337)
    for n in (1, 2, 3, 7, 11, 25, 100):
        trials = 140
        signs = [rng.choice((-1, 1)) for _ in range(trials)]
        out = [rng.choice((-1, 1)) for _ in range(trials)]
        mm = F(sum(signs), trials)
        mp = F(sum(out), trials)
        weight = [0]*trials
        for j in range(n*n+2*n):
            row = signs[:] if j < n*n else (
                [rng.choice((-1, 1)) for _ in range(trials)] if j < n*n+n else out[:])
            rng.shuffle(row)
            weight = [x+y for x, y in zip(weight, row)]
        gamma = [F(z, n*n+2*n) for z in weight]
        assert abs(sum(gamma)/trials-mm) <= F(4, n+2)
        u, v = 2, 9
        adjusted = sum(-g*(v-u)-s*(u-v) for g, s in zip(gamma, signs))/trials
        assert abs(adjusted) <= F(4*(v-u), n+2)
        # In general the cancellation is false before averaging.
        assert any(g != s for g, s in zip(gamma, signs))
        assert -1 <= mm <= 1 and -1 <= mp <= 1


if __name__ == "__main__":
    test_means()
    print("two port tests", test_sign(), "and mixed crossing averages OK")
