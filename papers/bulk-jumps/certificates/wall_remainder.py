"""Exact path / first-record checks for WallRemainder and TipEntry.

These tests check finite estimates and orientations, not global optimality.
"""
from fractions import Fraction as Q
from math import isqrt
from itertools import product
from random import Random


def path_costs():
    rng = Random(6103)
    pool = [(Q(1), Q(0))]
    for a, b, h in ((3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25)):
        for x, y in ((a, b), (b, a)):
            for s in (1, -1):
                pool.append((Q(x, h), Q(s*y, h)))
    cases, escapes, hits = 0, 0, 0
    while cases < 1000:
        # Give some paths a systematic drift toward the upper wall.
        path = rng.choices(pool, k=rng.randrange(4, 24))
        if rng.randrange(2):
            path = [(a, abs(b)) for a, b in path]
        width = sum(a for a, b in path)
        m = int(-(-width // 1))
        sigma = m-width
        if m < 2 or len(path) <= m or sigma > Q(1, 10):
            continue
        cases += 1
        threshold = 2*(1+sigma)
        r2 = threshold*width
        r = Q(isqrt(r2*10**10//1)+1, 100000)
        assert r*r >= r2
        # Measure from the endpoint. The test interval is a singleton.
        y, cost = Q(0), Q(0)
        leave = False
        for a, b in reversed(path):
            assert a*a+b*b == 1
            lo, hi = sorted((y, y-b))
            if b:
                inside = max(Q(0), min(r, hi)-max(-r, lo))
                cost += inside*abs(b)/a
            y -= b
            leave |= abs(y) > r
        assert cost >= threshold
        escapes += int(leave)

        # Piecewise linear test function phi=positive part of (1-|y|).
        # Choose the vertical section at a vertex outside (-1,1).
        y, cost = Q(0), Q(0)
        for a, b in reversed(path):
            lo, hi = sorted((y, y-b))
            if b:
                inside = max(Q(0), min(1, hi)-max(-1, lo))
                cost += inside*abs(b)/a
            y -= b
            if abs(y) >= 1:
                assert width*cost >= 1
                hits += 1
                break
    assert escapes > 100 and hits > 500
    return cases, escapes, hits


def records():
    # Coordinates (p,j). The original two slants and two horizontals.
    steps = ((0, 1), (1, 1), (-1, 0), (1, 0))
    neg, pos, reflected = 0, 0, 0
    for path in product(steps, repeat=8):
        points = [(0, 0)]
        for dp, dj in path:
            p, j = points[-1]
            points.append((p+dp, j+dj))
        p, j = points[-1]
        if p > 0:
            if p <= j:
                pos += 1
                alt = [(1, 1)]*p+[(0, 1)]*(j-p)
                assert tuple(map(sum, zip(*alt))) == (p, j)
                continue
            reflected += 1
            points = [(y-x, y) for x, y in points]
            path = tuple((dj-dp, dj) for dp, dj in path)
            p = j-p
            assert p < 0
        else:
            neg += 1
        pp = jj = 0
        for k, (x, y) in enumerate(points):
            if pp == p:
                break
            if x < pp:
                assert points[k-1] == (pp, y) and path[k-1] == (-1, 0)
                assert x == pp-1 and jj <= y
                pp, jj = x, y
        assert pp == p and jj <= j
    assert neg+pos+reflected == 4**8 and reflected > 0
    return neg, pos, reflected


if __name__ == "__main__":
    print("paths, strip exits, section tests", *path_costs())
    print("first records, two directions, reflected records", *records())
