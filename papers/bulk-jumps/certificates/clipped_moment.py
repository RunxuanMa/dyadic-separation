"""Exact finite checks of ClippedMoment and WingSweep; no continuum conclusion is inferred."""
from fractions import Fraction as F
from itertools import product
from random import Random


def k(u, z, c):
    h = max(0, z-c)
    return h*(2*(u-c)-h)


def rec():
    n = 0
    for u, v, z, c, e in product(range(-4, 5), range(-4, 5), range(-4, 5),
                                  range(5), (F(1, 3), F(1, 2), F(1, 11))):
        z0 = e*u+(1-e)*z
        assert k(v, z, c)-k(u, z0, c) <= 2*max(0, z-c)*(v-u)
        n += 1
    return n


def boundary():
    n = 0
    for a, b, c, e in product(range(-6, 7), range(-6, 7), range(-5, 6), (-1, 1)):
        # One upward contact from (a,0) to (b,e(a-b)), order is (u,v).
        v0, v1 = 0, e*(a-b)
        t = v0+e*(a-c)
        assert t == v1+e*(b-c)
        if a <= c <= b:
            x = (a, v0) if e == 1 else (b, v1)
            assert t == x[1]-abs(x[0]-c)
        if b <= c <= a:
            x = (a, v0) if e == 1 else (b, v1)
            assert t == x[1]+abs(x[0]-c)
        n += 1
    return n


def oscillations():
    count = 0
    for u in product(range(4), repeat=7):
        v = sum(abs(a-b) for a, b in zip(u, u[1:]))
        starts = 0
        for t in range(3):
            starts += (u[0] > t)+sum(a <= t < b for a, b in zip(u, u[1:]))
        assert 2*starts == v+u[0]+u[-1]
        count += 1
    return count


def segment():
    rng = Random(714)
    count = 0
    for n in range(51):
        for _ in range(360):
            a, *u, b = [rng.randrange(-30, 31) for k in range(n+2)]
            c = rng.randrange(-30, 31)
            # Give each unmarked connecting slant segment its worst allowed drop.
            total = sum(rng.randrange(7) for k in range(n))
            points = [a]+u+[b]
            change = total-sum(abs(x-y) for x, y in zip(points, points[1:]))
            assert change+abs(a-c)+abs(b-c) >= total-2*sum(abs(x-c) for x in u)
            count += 1
    return count


def moving():
    # This is a feasible displacement field on a finite substrip with only
    # the left wall pinned. Increasing i is the inward direction.
    for m in (21, 500, 3900):
        for r in (2, 13):
            p = {}
            for j in range(r+2):
                for i in range(j % 2, m+1, 2):
                    u = int(0 < j <= r and (i-1)*r >= (r-j)*m)
                    p[i, j] = u, (2 if j == r+1 else u)
                    if not i:
                        assert u == 0
            for (i, j), (u, v) in p.items():
                if (i+2, j) in p:
                    assert p[i+2, j][0] >= u
                for e in (-1, 1):
                    if (i+e, j+1) in p:
                        h, d = p[i+e, j+1]
                        assert d+e*h >= v+e*u


if __name__ == "__main__":
    moving()
    print("geometric recursions", rec(), "cut endpoints", boundary())
    print("coarea", oscillations(), "segments", segment(), "and moving examples OK")
