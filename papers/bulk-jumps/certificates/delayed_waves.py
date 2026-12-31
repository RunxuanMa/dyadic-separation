"""Finite parity, cone-order, distance and sign checks for DelayedWaves.

Uses exact rationals, with 1.73 < sqrt(3) < 1.74. No feasibility or
optimality inference for the original n-point problem from these tests.
"""
from fractions import Fraction as F
from math import ceil


def step_test(m, phase, start, width, length, K):
    # Horizontal index in half units. Include one-site waves, also on walls.
    seeds = tuple((width // 2 + i * width) * 2 + (phase ^ (start % 2))
                  for i in range(K))
    previous = None
    seen = 0
    for j in range(start, start + length):
        # Value 1 inside a wave, 0 elsewhere. r is number of crossed edges.
        row = {}
        for i in range((phase + j) % 2, 2*m + 1, 2):
            r = sum((i >= x - (j-start)) + (i > x + (j-start)) for x in seeds)
            row[i] = r
        ordered = list(row.values())
        assert ordered[0] == 0 and ordered[-1] == 2*K
        assert set(ordered) == set(range(2*K + 1))
        for left, right in zip(ordered, ordered[1:]):
            assert 0 <= right - left <= 1
        if previous:
            for i, r in row.items():
                for x in (i-1, i+1):
                    if x in previous:
                        s = previous[x]
                        if r != s:
                            assert r % 2 == 1 and s % 2 == 0 and abs(s-r) == 1
                            seen += 1
        previous = row
    return seen


def rational_checks():
    assert F(173, 100)**2 < 3 < F(174, 100)**2
    for J in (F(1, 20), F(1, 2), F(1), F(3, 2), F(3), F(20)):
        K = ceil(64 / J**2)
        d = J / 4
        assert 2*K*d**2 >= 8
        for E in (F('1.29130'), F('1.32007'), F(2)):
            for g in (F(1, 1000), F(1, 10**6)):
                step = E*g*g/(4*K)
                assert (1-step)**2 + (g*d)**2 > 1
                assert (F(1, 2)-step)**2 + F(3, 4) + F(173, 100)*g*d + (g*d)**2 > 1
    assert F(1, 2)*F(3, 8)*F(1, 2) - 2*F(5, 8)*F(3, 100)**2 > F(1, 20)


if __name__ == "__main__":
    rational_checks()
    count = sum(step_test(K*w, phase, start, w, length, K)
                for K in (1, 3, 8, 64) for w in (8, 9, 15)
                for phase in (0, 1) for start in (0, 1, 2)
                for length in (3, 5))
    print(f"ok, checked {count} slant transitions with nonconstant offset")
