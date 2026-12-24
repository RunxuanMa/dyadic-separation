"""Additional strict inequalities for the short proofs in two-to-five.md.

The original verify.py is kept unchanged. This script reports a rigorous
margin at every *positive* mesh endpoint and counts all zero-end ties.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import isqrt

from verify import C, D, H, Q, cut, distances, score, vertices


def corner_check():
    # F(0) = a + b sqrt(2), F'(0+) = -c - d sqrt(2).
    entries = [
        (5, 5, 6, 3, 0, Fraction(1, 2)),
        (6, 5, 8, 5, 0, 2),
        (7, 6, 12, 6, 1, Fraction(5, 2)),
        (8, 5, 16, 8, 4, 4),
    ]
    for n, k, a, b, c, d in entries:
        q = Fraction(k, 20)
        if b <= q * d:
            raise ArithmeticError("invalid radical sign")
        lower = (a - q * c) * Q + (b - q * d) * isqrt(2 * Q**2)
        m = distances(cut(k), 20, True)
        upper = max(score(m, left + right) for j in range(4)
                    for left in combinations(range(4), j)
                    for right in combinations_with_replacement(range(4, 12), n-j))
        if upper >= lower:
            raise ArithmeticError("corner tangent failed")
        print("corner tangent", n, "strict margin x Q >=", lower - upper)


def tangent_lower(l, r):
    # Integer floor lower bound for Q times the tangent at l/D evaluated at r/D.
    m = distances(C + [(H, l)], D, True)
    return score(distances(C, D, False), range(4)) + sum(
        (2 * (H*H + x*y) * (Q//D)**2) // m[j][4]
        for x, y, j in ((l, r, 0), (D-l, D-r, 2)))


def squared_lengths(points):
    return sorted((x-u)**2 + (y-v)**2
                  for (x, y), (u, v) in combinations(points, 2))


def strict_endpoints():
    target = squared_lengths(C + [(H, 0)])
    for case in range(4):
        start, stop = (2000, 5000) if case == 0 else (0, 2000)
        margin = None
        total = ties = 0
        for l in range(start, stop, 20):
            for h in (l, l+20):
                bound = tangent_lower(l, h)
                for points in vertices(h, case):
                    m = distances(points, D, True)
                    for rest in combinations_with_replacement(range(2, len(points)), 3):
                        indices = (0, 1) + rest
                        total += 1
                        gap = bound - score(m, indices)
                        if h > 0:
                            if gap <= 0:
                                raise ArithmeticError((case, l, h, gap))
                            margin = gap if margin is None else min(margin, gap)
                        elif gap <= 0:
                            if squared_lengths([points[i] for i in indices]) != target:
                                raise ArithmeticError("unexplained zero-end overlap")
                            ties += 1
        print("case", case, "comparisons", total, "ties at zero", ties,
              "positive-end margin x Q >=", margin)


if __name__ == "__main__":
    corner_check()
    strict_endpoints()
