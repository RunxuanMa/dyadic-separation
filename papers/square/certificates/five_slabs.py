#!/usr/bin/env python3
"""Replay the five rational slabs in the proof for five sites.

Python 3.9+ with the standard library. The vertices are constructed using
rational coordinates. Boundary choices are kept with multiplicity to
reproduce the counts in the paper. No floating-point operation is used.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import isqrt

N = 10**4                            # coordinate denominator
M = 10**8                            # score denominator
H = F(1, 2)
CORNERS = ((0, 0), (1, 0), (1, 1), (0, 1))
# Left endpoint, right endpoint, tangent abscissa, predicted endpoint gaps.
SLABS = (
    ("0", ".04", "0", 23517522, 30873),
    (".04", ".13", ".07", 185149, 641448),
    (".13", ".2", ".16", 1226012, 2043123),
    (".2", ".32", ".235", 77592, 802942),
    (".32", ".5", ".38", 1507258, 4238168),
)


def upper(z):
    """An upper integer bound for M times the length sqrt(z)/N."""
    return 1 + isqrt(z * (M // N)**2)


def scaled(x):
    y = x * N
    if int(y) != y:
        raise ValueError(f"Nonintegral coordinate {y}")
    return int(y)


def squares(points):
    points = [(scaled(x), scaled(y)) for x, y in points]
    return tuple(sorted((x-u)**2 + (y-v)**2
                        for (x, y), (u, v) in combinations(points, 2)))


def tangent_lower(p, h):
    """Lower integer bound for M times the tangent at p evaluated at h."""
    low = 4*M + 2*(upper(2*N*N) - 1)
    for x, y in ((p, h), (1-p, 1-h)):
        i, j = scaled(x), scaled(y)
        numerator = 2*((N//2)**2 + i*j) * (M//N)**2
        low += numerator // upper((N//2)**2 + i*i)
    return low


def choices(h, group):
    """Yield all endpoint lists in a single relaxation at height h."""
    d = h/4 if group == 2 else 0
    k = F(11, 10)*h if group == 1 else h
    if group == 0:
        gaps = ((H, h), (h, H), (H, H))
    else:
        gaps = [(x, y) for x in (F(1, 4), H)
                for y in (H+k-x, H-d)]
    polygon = CORNERS
    if group == 3:
        polygon = ((0, 0), (1-h/2, 0), (1, h/2), (1, 1), (0, 1))
    for x, y in gaps:
        for u, v in product((0, H-x), (d, H-y)):
            for rest in combinations_with_replacement(polygon, 3):
                yield ((u, v+y), (u+x, v)) + rest


def endpoint(groups, h, p):
    reference = squares(CORNERS + ((H, 0),))
    tested = ties = 0
    largest = 0
    for group in groups:
        for points in choices(h, group):
            tested += 1
            z = squares(points)
            if h == 0 and z == reference:
                ties += 1
            else:
                largest = max(largest, sum(map(upper, z)))
    if tested != (240 if groups == (0,) else 1200):
        raise ArithmeticError(f"Unexpected number of tests at h={h}")
    if ties != (8 if h == 0 else 0):
        raise ArithmeticError(f"Unexpected zero-endpoint tie count {ties}")
    return tangent_lower(p, h) - largest, tested, ties


def main():
    total = equal = 0
    print("left right tangent gap_left gap_right")
    for left, right, tangent, expected_l, expected_r in SLABS:
        groups = (1, 2, 3) if F(right) <= F(1, 5) else (0,)
        gaps = []
        for h, expected in ((F(left), expected_l), (F(right), expected_r)):
            gap, count, ties = endpoint(groups, h, F(tangent))
            if gap != expected or gap <= 0:
                raise ArithmeticError(f"h={h}, got {gap}, expected {expected}")
            total += count
            equal += ties
            gaps.append(gap)
        print(left, right, tangent, *gaps)
    print(f"Verified {total} endpoint lists including {equal} exact ties at zero.")


if __name__ == "__main__":
    main()
