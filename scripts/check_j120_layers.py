"""Integer checks for the two-layer depth bound applied to J(120).
Use together with the earlier triangle capacity certificate.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import isqrt, lcm

from check_j120_strips import R, oler

if not __debug__:
    raise RuntimeError("enable assertions")

# Side length is l/4. The two subintervals meet at 97/4.
B = lcm(24000, 25000, 97000, 2**13)
Q = 10**6
S = 8*B*Q


def table(l):
    step = 4*B//(1000*l)
    assert step*1000*l == 4*B
    h = step*R[13]
    r = [a*step for a in R[:13] for _ in range(4)] + [h]*8
    last = 0
    for k in range(1, 18):
        c = max(k, min(2*k-4, 2+isqrt(24**2+(k-2)**2-1)))
        b = B//2-500*k*step
        assert b >= h
        r += [b]*(2*(c-last))
        last = c
    assert last == 30 and len(r) == 120
    return r


def measure():
    weights = Counter()
    for d in table(96):
        for x, y in product((d, B-d), (0, B)):
            weights[x, y] += 1
            weights[y, x] += 1
    assert sum(weights.values()) == 960
    return weights


W = measure()


@lru_cache(None)
def low(x, y=0):
    return sum(w*isqrt(Q*Q*((x-a)**2+(y-b)**2))
               for (a, b), w in W.items())


def high(x, y=0):
    return low(x, y)+960


def prices(l, d1, d2):
    h = B*4*R[13]//(l*1000)
    z = B*4*866//(l*1000)
    assert 0 < d1 < d2 and 0 < 2*z < h < B//2
    assert 4*866**2 < 3*1000**2
    tests = [0, 0, 0]

    def normal(x, size):
        if x+size < h:
            return
        for j, price in enumerate((d1, d2), 1):
            tests[j] += 1
            if (low(x+size)-high(x, j*z))*100 <= price*S:
                assert size % 2 == 0
                normal(x, size//2)
                normal(x+size//2, size//2)
                return

    def mixed(x, y, size):
        if x+size < h or y+size < h or y > x:
            return
        tests[0] += 1
        bound = low(x+size)+low(y+size)-high(x, y)-high(h)
        if bound*100 > 2*d2*S:
            return
        assert size % 2 == 0
        for i, j in product((0, size//2), repeat=2):
            mixed(x+i, y+j, size//2)

    normal(0, B//2)
    mixed(0, 0, B//2)
    print("right side length times 4", l, "cells tested", tests)


def trial(l):
    # Coordinates in millionths of the separation unit.
    t, a = 10**6, 866026
    side = l*(t//4)
    data = ([(0, j*t) for j in range(10)] +
            [(a, j*t+t//2) for j in range(5)] +
            [(2*a, j*t) for j in range(4)] +
            [(2*a+j*t, 0) for j in range(1, 8)] +
            [(2*a+t, t), (2*a+2*t, t), (2*a+t, 2*t), (2*a+7*t//2, a)])
    pts = [(side-x if i else x, side-y if j else y)
           for x, y in data for i, j in product((0, 1), repeat=2)]
    assert len(pts) == 120
    assert all(0 <= c <= side for p in pts for c in p)
    ds = [(x-u)**2+(y-v)**2 for (x, y), (u, v) in combinations(pts, 2)]
    assert len(ds) == 7140 and min(ds) >= t**2
    total = sum(isqrt(d*Q*Q) for d in ds)
    print("trial", l, "lower", total, "over", side*Q)
    return total*100//(side*Q)


def main():
    oler()
    energy2 = sum(low(x) for x in table(96))
    for a, b, d1, d2 in [(96, 97, 208, 348), (97, 100, 200, 330)]:
        prices(b, d1, d2)
        lower = trial(a)
        for l in (a, b):
            top = 2*sum(high(x) for x in table(l))-energy2
            print("side times 4", l, "upper before depth", top, "over", 2*S)
            loss = 2*(10*d1+5*d2)
            assert 100*top < 2*S*(lower+loss)
    print("strict separation through 1/24")


if __name__ == "__main__":
    main()
