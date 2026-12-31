"""Independent finite consistency tests for BrokenRows.md, not proof by sampling.

Run with Python 3.10+. All the inequalities for arbitrary path lengths,
the stress estimates and the limit argument are proved in the note.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions.")


def gaps():
    # Test the case when the minority run has to avoid interior bad rows.
    # q+1 rows including both endpoints, at most floor((q+1)/20) bad.
    count = 0
    for q in range(1, 59):
        for minority in range(q // 2 + 1):
            majority = q - minority
            turns = [(r, r + minority) for r in range(majority + 1)]
            assert 2 * ((q + 1) // 20) < len(turns)
            for size in range((q + 1) // 20 + 1):
                for bad in combinations(range(1, q), size):
                    assert any(i not in bad and j not in bad for i, j in turns)
                    count += 1
    return count


def turns():
    # Generate endpoint coefficients by adding the projected inequalities,
    # independently of the stated sign at a turn. Arbitrary interior U-differences
    # bounded below by -1 must cost at most two units in a reordered run.
    count = 0
    negative_control = False
    for n in range(1, 15):
        for word in product((-1, 1), repeat=n):
            directions = sorted(word)
            assert sum(directions) == sum(word)
            for steps in (directions, list(reversed(directions))):
                coeff = Counter()
                for i, sign in enumerate(steps):
                    coeff[i] += sign
                    coeff[i + 1] -= sign
                assert abs(coeff[0]) == abs(coeff[n]) == 1
                inside = [coeff[i] for i in range(1, n)]
                if steps == directions:
                    assert all(c >= 0 for c in inside) and sum(inside) <= 2
                else:
                    negative_control |= any(c < 0 for c in inside)
            count += 1
    assert negative_control
    return count


def scales():
    # Powers of (D,R,k). Write D=e R, k=R^6/f with e,f -> 0 independently.
    D, R, k = (1, 0, 0), (0, 1, 0), (0, 0, 1)

    def combine(*args):
        return tuple(sum(c * v[i] for c, v in args) for i in range(3))

    r = combine((1, R), (-F(1, 2), k))
    v = combine((1, R), (-F(1, 4), k))
    a = combine((1, D), (-1, k))
    T = combine((1, r), (1, k))
    h = combine((3, R))
    tests = [
        ((1, D), (-1, R)),                 # strips and dyads
        ((1, r), (2, R)),                  # r / xi^2
        ((4, R), (-1, T)),                 # R^4 / T
        ((1, a), (1, D), (-2, r)),         # transverse error
        ((3, D), (-3, R)),                 # horizontal walls
        ((3, D), (-2, k), (9, R)),
        ((4, R), (1, D), (-1, k)),         # very long paths
        ((1, a), (1, T)),                  # diagonal step errors
        ((1, a), (1, h), (1, D)),          # turns and unbroken rows
        ((2, a), (1, h), (1, T), (3, R)),  # squared broken-row error
        ((1, D), (1, r), (-2, v)),         # curved strip
        ((1, a), (-2, v)),                 # direction error
    ]
    for factors in tests:
        d, x, z = combine(*factors)
        assert d >= 0 and -z >= 0 and d + x + 6 * z <= 0
        assert (d, x, z) != (0, 0, 0)
    assert (3 - F(1, 8)) / 2 == F(23, 16)
    return len(tests)


if __name__ == "__main__":
    print("gap tests", gaps())
    print("run words", turns())
    print("vanishing terms", scales())
