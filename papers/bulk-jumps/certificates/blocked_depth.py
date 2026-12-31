"""Small exact independent checks of BlockedDepth and its direction convention.

Coordinates are in the two unit lattice directions. All tests use integer arithmetic.
This is a finite regression test, independent of the interval proof.
"""
from itertools import product


def n2(u, v):
    return u*u + u*v + v*v


def check(d, r):
    pool = [(u, v) for u, v in product(range(-12, 13), repeat=2)
            if n2(u, v) <= r]
    # |(u,v)| <= sqrt(r), |u|,|v| <= 2*sqrt(r/3).
    assert 4*r < 3*12**2
    earlier = [sum(1 << j for j, (x, y) in enumerate(pool[:i])
                   if n2(u-x, v-y) >= d*d)
               for i, (u, v) in enumerate(pool)]
    blocked = [frozenset((x, y)
                         for x in range(u//d-2, u//d+3)
                         for y in range(v//d-2, v//d+3)
                         if n2(u-d*x, v-d*y) < d*d)
               for u, v in pool]
    count = 0
    minimal = None

    def visit(mask, points, labels):
        nonlocal count, minimal
        if points:
            count += 1
            assert len(labels) >= len(points)
            exact = all(u % d == v % d == 0 for u, v in points)
            for a, b in ((1, 0), (0, 1), (1, 1)):
                # The two opposite normals are covered by the two orders.
                sites = sorted(a*u+b*v for u, v in points)
                available = sorted(d*(a*u+b*v) for u, v in labels)
                for sign in (1, -1):
                    if sign < 0:
                        sites = [-x for x in reversed(sites)]
                        available = [-x for x in reversed(available)]
                    gap = 0
                    for x, y in zip(sites, available):
                        gap += x-y
                        assert gap >= 0
                    assert (gap == 0) == exact
                    if gap > 0 and (minimal is None or gap < minimal):
                        minimal = gap
                    for k in range(sites[0]//d, sites[-1]//d + 1):
                        w = sum(min(d, max(0, (1+k)*d-x)) for x in sites)
                        assert w <= d*sum(y <= k*d for y in available)
        while mask:
            i = mask.bit_length()-1
            mask ^= 1 << i
            visit(mask & earlier[i], points + [pool[i]], labels | blocked[i])
    visit((1 << len(pool))-1, [], frozenset())
    return count, minimal


if __name__ == "__main__":
    for d, r, expected in ((2, 7, 8938), (3, 13, 25683), (4, 20, 22528)):
        count, gap = check(d, r)
        assert count == expected
        print(f"d={d} r={r} subsets={count} min positive gap={gap}/{d}")
