"""Finite checks for FallingCut.  No optimality or jump is tested."""
from fractions import Fraction as Q
from itertools import product


def exponents():
    p, u, b, k = map(Q, (".570", ".46", ".15", ".001"))
    assert 1 - p < u < min(Q(1, 2), (2 - p) / 3)
    assert k + 2 * u < 1 and k + 3 * u + p < 2
    assert k + u < 1 and k + p - 1 + 3 * u < 1
    assert max(1 - p - 3 * b, 1 - p - u,
               k - p, k - 1 + 2 * u) == -Q(".020")


def records():
    # Doubled x, row number.  K=(x2+row)/2.
    directions = [(2, 0), (-2, 0), (-1, -1), (1, -1)]
    assert [d for d in directions if sum(d) == 2] == [(2, 0)]
    checked = 0
    for walk in product(directions, repeat=8):
        peak = k = row = x = 0
        last = None
        for dx, dj in walk:
            x, row = x + dx, row + dj
            k = (x + row) // 2
            if k > peak:
                assert k == peak + 1 and (dx, dj) == (2, 0)
                if last:
                    assert x - dx - last[0] == last[1] - row >= 0
                peak, last = k, (x, row)
        checked += 1
    print(checked, "labelled walks, both signs by reflection")


if __name__ == "__main__":
    exponents()
    records()
