"""Finite checks for ExteriorMax and LogUpper. Standard library only.

Check the hexagonal escape lemma, using a sparse wall at x=0 and both
parity classes.  Use coordinates multiplied by six to include non-lattice
centers.  Test the torus sampling identity and corner score identity
separately. Integers are used throughout.
"""

from collections import Counter, defaultdict
from math import gcd, isqrt


def doubled_radius(x, y):
    # x,y are six times the indicated relative coordinates.
    return max(2 * abs(y), abs(x + y), abs(x - y))


def escape(r):
    """Check the one-sided short-row argument by testing the line invariants."""
    # For center on the vertical wall, x is six times a nonnegative integer.
    # y runs in all six possible classes. In these units a safe projection
    # with sign s has constant coordinate x+s*y along (1,-s).
    cases = Counter()
    t = 12 * r
    for x in range(0, 8 * t + 1, 6):
        for y in range(-4 * t, 4 * t + 1):
            if doubled_radius(x, y) <= 2 * t + 48:
                continue
            diag = [s for s in (1, -1) if abs(x + s * y) > t]
            assert len(diag) + (2 * abs(y) > t) >= 2
            if len(diag) == 2:
                cases["two diagonals"] += 1
                continue
            assert 2 * abs(y) > t + 12
            if x % 12 == 0:
                cases["wall row"] += 1
                continue
            # To bound the other projection from below, step back from
            # (x,y) along (1,s) and get the same upper bound on the first.
            (s,) = diag
            a, b = x - 6, y - s * 6
            assert a >= 0 and a % 12 == 0 and 2 * abs(b) > t
            assert abs(a + s * b) > t
            cases["short row"] += 1
    assert min(cases.values()) > 0 and len(cases) == 3
    return cases


def orbit(M, k, parity):
    g = gcd(M, k)
    m0, k0 = M // g, k // g
    L = pow(k0, -1, m0)
    H = L * k0
    Z = 2 * H
    N = 2 * M * k // g

    def phase(x, y):
        x -= parity
        return ((x - y) // 2 % g, (H * x + (1 - H) * y) % N)

    counts = defaultdict(set)
    for i in range(2 * M):
        for l in range((parity - i) % 2, 2 * k, 2):
            a, b = phase(i, l)
            counts[a].add(b)
            assert phase(i + 2 * M, l + 2 * k) == (a, b)
            assert phase(i + 1, l + 1) == (a, (b + 1) % N)
            assert phase(i + 1, l - 1) == ((a + 1) % g, (b + Z - 1) % N)
            assert phase(i + 2, l) == ((a + 1) % g, (b + Z) % N)
            assert phase(i, -l) == phase(i, 2 * k - l)
    assert len(counts) == g and all(len(v) == N for v in counts.values())
    return g * N


def alternating(M, k):
    # Approximate distances by downward rounding each to the same integer
    # mesh, so that the combinatorial equality is checked exactly.
    assert M % 2 == k % 2 == 0
    grid = [(i, l) for i in range(M + 1) for l in range(k + 1)]
    scale = 10**10
    sign = [(-1) ** (i + l) for i, l in grid]
    S = {1: 0, -1: 0}
    force = [0] * len(grid)
    for a, (i, l) in enumerate(grid):
        for b in range(a):
            j, u = grid[b]
            d2 = (k * (i - j)) ** 2 + (M * (l - u)) ** 2
            d = isqrt(d2 * scale**2) // (M * k)
            if sign[a] == sign[b]:
                S[sign[a]] += d
            force[a] += d
            force[b] += d
    assert 2 * (S[1] - S[-1]) == sum(u * v for u, v in zip(force, sign))
    assert S[1] > S[-1]
    return len(grid)


if __name__ == "__main__":
    c = Counter()
    for r in (1, 2, 3, 6, 11, 17, 32, 64, 100):
        c.update(escape(r))
    print("wall cases", dict(c))
    seeds = [(5, 3), (12, 7), (19, 11), (26, 15), (31, 18)]
    print(
        "phase checks",
        sum(
            orbit(g * M, g * k, e)
            for M, k in seeds
            for g in (1, 2, 3, 4, 7)
            for e in (0, 1)
        ),
    )
    print("corner sites", sum(alternating(M, k) for M, k in ((10, 6), (24, 14), (38, 22))))
