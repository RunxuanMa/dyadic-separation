"""Exact rational examples for DiagonalWave.md.

Run without flags to verify all examples. With --points N, print the
common denominator followed by N pairs of integer numerators.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

# n, M, k, L, R, amplitude numerator, phase index, published distance.
# Source for the last column: Packomania, csq/csq.html, 30-Nov-2026.
SAMPLES = [
    (3402, 107, 62, 19, -11, 76109653613, 2941, "0.018641071708"),
    (5082, 131, 76, 19, -11, 125552578008, 8329, "0.015211898513"),
    (7268, 157, 91, 19, -11, 121382800202, 7381, "0.012701494388"),
    (7743, 162, 94, 50, -29, 60731693619, 1776, "0.012299484915"),
    (7920, 164, 95, 19, -11, 106948512898, 9919, "0.012164849936"),
    (8415, 169, 98, 19, -11, 146103003437, 13083, "0.011795595010"),
    (8787, 173, 100, 45, -26, 17077524495, 10899, "0.011550428968"),
    (9116, 176, 102, 19, -11, 131661311353, 5804, "0.011331369555"),
    (9844, 183, 106, 19, -11, 117228431886, 12350, "0.010902302291"),
]
SCALE = 10**13
H = 10**17


def construct(M, k, L, R, A, j0):
    W = 2*M*k
    den = 4*W*SCALE*M*M*k*k
    s = M*M+k*k

    def wave(t):
        # 2W F_c(t/W), where c=(2*j0+1)/(2W).
        return W-1-(t+j0) % W-(t-j0-1) % W

    grid, points = [], []
    for j in range(k+1):
        for i in range(j % 2, M+1, 2):
            a, b = i*(den//M), j*(den//k)
            grid.append((a, b))
            p = wave(L*i*k+R*j*M)
            q = wave(L*i*k-R*j*M)
            points.append((a+A*s*M*(p+q), b+A*s*k*(p-q)))
    return grid, points, den


def spacing(points, den, M, k):
    # Independent square-bin check. Any pair not visited is farther
    # apart than twice the bin side. The original grid has spacing > 1/M.
    side = den//M
    bins = {}
    low2 = (2*side)**2
    for x, y in points:
        assert 0 <= x <= den and 0 <= y <= den
        i, j = x//side, y//side
        for r in range(i-2, i+3):
            for s in range(j-2, j+3):
                for a, b in bins.get((r, s), ()):
                    low2 = min(low2, (x-a)**2+(y-b)**2)
        bins.setdefault((i, j), []).append((x, y))
    assert low2*(M*k)**2 > (M*M+k*k)*den**2
    return isqrt(low2*10**30)//den


def score(M, k, grid, points, den):
    """Convex tangent lower bound, with unit directions truncated to H."""
    @lru_cache(None)
    def prefix(dj, parity):
        sx, sy = [0], [0]
        for di in range(-M, M+1):
            a, b = di*k, dj*M
            r = a*a+b*b
            if r and di % 2 == parity:
                x = isqrt((a*H)**2//r)
                y = isqrt((b*H)**2//r)
                sx.append(sx[-1]+(x if a >= 0 else -x))
                sy.append(sy[-1]+(y if b >= 0 else -y))
            else:
                sx.append(sx[-1])
                sy.append(sy[-1])
        return sx, sy

    total = 0
    for (a, b), (x, y) in zip(grid, points):
        i, j = a*M//den, b*k//den
        gx, gy = 0, 0
        for r in range(k+1):
            sx, sy = prefix(j-r, (j-r) % 2)
            gx += sx[i+M+1]-sx[i]
            gy += sy[i+M+1]-sy[i]
        total += (x-a)*gx+(y-b)*gy
    n = len(points)
    # At each point at most n-1 truncated terms per component, each
    # in error by less than 1/H. Coordinate shifts are bounded by 1.
    return F(total-2*n*(n-1)*den, den*H)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--points", type=int)
    args = parser.parse_args()
    seen = set()
    for n, M, k, L, R, A, phase, table in SAMPLES:
        if args.points is not None and n != args.points:
            continue
        grid, points, den = construct(M, k, L, R, A, phase)
        assert len(points) == n and n not in seen
        seen.add(n)
        low = spacing(points, den, M, k)
        assert F(low, 10**15) > F(table)
        gain = score(M, k, grid, points, den)
        assert gain > 0
        if args.points is not None:
            print(den)
            for x, y in points:
                print(x, y)
            return
        print(n, "spacing >= 0.%015d" % low, "score gain >=", gain//1)
    assert len(seen) == 9


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    main()
