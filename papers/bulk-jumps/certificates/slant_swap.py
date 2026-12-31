"""Finite tests for SlantSwap sections 2 and 5, including one-sign tails."""

from itertools import product
from fractions import Fraction


def test_paths():
    tested = 0
    tails = set()
    # Values are in common integer units. The exterior signs extend to infinity.
    for steps in product((-2, -1, 0, 1, 2), repeat=5):
        heights = [0]
        for d in steps:
            heights.append(heights[-1]+d)
        cap = max(0, heights[-1])
        tests = [
            [cap-y for y in heights],
            [max(cap-y, 0)**2 for y in heights],
        ]
        increments = (0, *steps, 0)
        for signs in product((-1, 1), repeat=len(increments)):
            # Placement of positive steps minimizing sum epsilon * du.
            plus = [i for i, v in enumerate(signs) if v == 1]
            minus = [i for i, v in enumerate(signs) if v == -1]
            if max((increments[i] for i in plus), default=-3) > min(
                (increments[i] for i in minus), default=3
            ):
                continue
            tail = signs[0], signs[-1]
            tails.add(tail)
            tested += 1
            for i in plus:
                for j in minus:
                    alt = list(signs)
                    alt[i], alt[j] = alt[j], alt[i]
                    assert sum(alt) == sum(signs)
                    diff = sum((e-s)*d for e, s, d in zip(alt, signs, increments))
                    assert diff == 2*(increments[j] - increments[i]) >= 0
            for values in tests:
                signed = sum((s-t)*f for s, t, f in zip(signs, signs[1:], values))
                assert signed >= 0
    assert len(tails) == 4
    return tested


def test_first_step():
    count = 0
    for i, j, k in product(range(13), repeat=3):
        d, e, r = (Fraction(y, 12) for y in (i, j, k))
        for t in range(1, j+1):
            h = Fraction(t, 12)
            count += 1
            assert e/2-min(d, r) >= e/4-max(0, d-h/4)
            assert h*max(0, d-h/4) <= d*d
    return count


if __name__ == "__main__":
    print("sorted sign words", test_paths())
    print("first step inequalities", test_first_step())
