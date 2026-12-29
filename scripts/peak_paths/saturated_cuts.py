"""Exact finite checks for SaturatedCuts.md. No numerical maximization."""
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from random import Random

from two_limits import s, R

assert __debug__


def eligible():
    for h in range(8, 10001, 4):
        for b in range(isqrt(3*(h+2)**2)-5, isqrt(3*(h+1)**2)-2):
            q, m = b-h, h//4
            n = (q+1)//2
            if gcd(b, h) != 1 or q-2 <= 2*m or n <= m or n+2+2*((n+5)//6) > 2*m:
                continue
            a = 1+s-2*s/(s*h-b)
            if 0 < a < R:
                yield h, q


def two_paths(h, q):
    m, n = h//4, (q+1)//2
    lens = m, n-m+2
    npairs = (n+5)//6
    assert lens[1]+2*npairs <= m
    binary = [(j, 0) for j in range(m-1)]+[(j, 2) for j in range(m-1, n)]
    pairs = [(6*i+t, 2*i+1) for i in range(npairs) for t in range(6)]
    total = 0
    for path in [binary, pairs]:
        # Ranks of times. Reflected times occur later and in reverse order.
        path = path[:n]
        path.extend((q-1-j, 2*h-t) for j, t in reversed(path[:-1]))
        assert len(path) == q
        prev = -1
        for i, (j, t) in enumerate(path):
            assert i == j and t >= prev
            prev = t
            total += 1
    return total


def pair():
    a = [0, 300, 1890, 4995, 8109, 9699, 10000, 10000]
    b = [0, 0, 301, 1891, 5005, 8110, 9700, 10000]
    for i in range(7):
        assert a[i] <= a[i+1] and b[i] <= b[i+1] and a[i] <= b[i+1]
    fees = [x*x-x*y+y*y-10000*y for x, y in zip(a, b)]
    assert min(fees[1:-1]) == 83811 and not fees[0] and not fees[-1]


def intervals(h, q):
    m = h//4
    full = (1 << h)-1
    possible = []
    for d, nu in product(range(5), range(4)):
        length = q-2+d*m
        def bits(i):
            j = (i*m+1) % h
            a = ((1 << min(length, h))-1) << j
            return ((a & full) | (a >> h))
        if (bits(nu) | bits(-nu-d)) != full:
            assert not d and not nu % 2
            possible.append(bits(nu))
    assert len(possible) == 2 and possible[0] | possible[1] == full
    return 20


def available():
    # Empty, tied and signed lists. Compare cuts at moving endpoints to
    # the two extreme heights of an event in a convex combination.
    rng = Random(983)
    tested = locked = lifts = 0
    for _ in range(500):
        n = rng.randrange(1, 7)
        q = rng.randrange(2, 6)
        times = sorted(rng.randrange(2, 10) for _ in range(n))
        other = sorted(rng.randrange(1, 10) for _ in range(n))
        vals = [[rng.randrange(-3, 4) for _ in range(q)] for j in range(n)]
        def rows(a):
            return sum(row[k] for row, k in zip(vals, a))
        def lens(a, u, x):
            for i in range(q-1):
                left = max([t for t, k in zip(u, a) if k <= i]+[-x])
                right = min([t for t, k in zip(u, a) if k > i]+[12-x])
                yield right-left
        choices = list(combinations_with_replacement(range(q), n))
        g = min(map(rows, choices))
        for a in choices:
            for x in (0, 1):
                v = [3*t+7*u for t, u in zip(times, other)]
                for i, (l, r) in enumerate(zip(lens(a, times, x), lens(a, other, x))):
                    lhs = max([t for t, k in zip(v, a) if k <= i]+[-10*x])
                    rhs = min([t for t, k in zip(v, a) if k > i]+[120-10*x])
                    assert rhs-lhs == 3*l+7*r >= 3*l
                    lifts += 1
            if rows(a) == g:
                tested += 1
                if not any(lens(a, times, 0)):
                    assert a[0] == 0 and a[-1] == q-1
                    assert all(x == y or i == j
                               for x, y, i, j in zip(times, times[1:], a, a[1:]))
                    locked += 1
    return tested, locked, lifts


if __name__ == "__main__":
    pair()
    grids = list(eligible())
    print(len(grids), "orders,", sum(two_paths(*p) for p in grids), "path steps,",
          sum(intervals(*p) for p in grids), "reflected slot checks")
    print(*available(), "minimizing assignments, zero-width assignments, cut lifts")
