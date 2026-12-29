"""Integer regression for PacketCuts. The asymptotic separation is analytic."""
from math import isqrt
from random import Random

assert __debug__


def check_packet():
    tables = pairs = 0
    for n in range(1, 10):
        for m in range(1, 12):
            for a in range(n + m - 1):
                for b in range(a, n + m - 1):
                    def move(i, d):
                        if i + d < a:
                            return -1
                        if i + d > b:
                            return n
                        return d

                    tables += 1
                    row = [[move(i, d) for d in range(n)] for i in range(m)]
                    for i in range(m):
                        for j in range(i, m):
                            for d in range(n):
                                for e in range(d, n):
                                    assert row[i][d] <= row[j][e]
                                    pairs += 1
                    for d in range(n):
                        if a <= d and d + m - 1 <= b:
                            # A complete fixed time gives an impenetrable boundary.
                            for r in row:
                                assert all(t < d for t in r[:d])
                                assert r[d] == d and all(t > d for t in r[d+1:])
    return tables, pairs


def grid(b, h, exponent):
    M, k = b, h
    for _ in range(exponent):
        M, k = 2*M + 3*k, M + 2*k
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T, H = Z - 1, Z//2
    E = h*Z - (-pow(b-h, -1, h) % h)*N
    assert T*T % N == 1 and T*Z % N == Z and T*H % N == H and E > 0
    return M, k, N, E, Z, T, H


def check_hits(b, h, exponent, rng):
    M, k, N, E, Z, T, H = grid(b, h, exponent)
    L = isqrt(k//k.bit_length()) + 1
    eqs = hits = joins = self_pairs = 0
    # Synthetic slot intervals, testing the arithmetic independently of low flags.
    for _ in range(12):
        first, second = rng.randrange(E), rng.randrange(E)
        short = [(i, first + i*80*L) for i in range(5)]
        long = [(i, second + i*(N//(2*L))) for i in range(6)]
        for i, n in short:
            Y = T*(H+n)
            for d in range(-15, 16):
                assert (Y + (d+i)*Z - d - T*(H+i*Z+n+d)) % N == 0
                eqs += 1
        # Each target interval has length N/(2L) up to rounding.
        for j, m in long:
            start = H+j*Z+m
            width = N//(2*L)
            wall = start + (-start) % k
            if (wall+1) % M == 0:
                wall += k
            assert start <= wall < start + width and T*wall % N == wall % N
            assert (wall+1) % M
            self_pairs += 1
            for i, n in short:
                count = 0
                for d in range(80*L):
                    x = H+i*Z+n+d
                    y = T*x % N
                    if (y-start) % N >= width or (x+1) % M == 0 or y == x % N:
                        continue
                    assert (y+1) % M and T*y % N == x % N
                    count += 1
                assert count >= 4  # allow further exclusions in the source list
                hits += count
                joins += 1
    return eqs, hits, joins, self_pairs


def check_order(rng):
    # Values and masses in the same arbitrary integer units as the time steps.
    checks = good = short = splits = 0
    for _ in range(20000):
        w, cap = 4000, 50
        m = rng.randrange(2, 9)
        size = rng.choice([80, 500])
        first = sorted(rng.choice([0, 1, 7, 31, 1900, 2010, 3500, w-size,
                                   w-size+1, w-size+2]) for i in range(m))
        mass = [rng.randrange(1, 1+cap//m) for i in range(m)]
        last = [a+size-v for a, v in zip(first, mass)]
        if last != sorted(last) or last[-1] > w:
            continue
        assert sum(mass) <= cap
        good += 1
        short += size == 80
        use_right = first[0] <= w//2
        at = []
        for i, a in enumerate(first):
            if i and a - first[i-1] > 3*cap:
                use_right = a <= w//2
                splits += 1
            if size == 80:
                at.append((size - m if use_right else 0)+i)
            else:
                at.append(size//2+i)
        for t in sorted({0, size, *at, *(s+1 for s in at)}):
            values = [a+t-v*(s < t) for a, v, s in zip(first, mass, at)]
            assert values == sorted(values)
            tol = m if size == 80 else 0
            assert -tol <= values[0] and values[-1] <= w + tol
            checks += 1
    assert 0 < short < good and splits > good
    return good, short, checks, splits


if __name__ == "__main__":
    rng = Random(105)
    print("packet tables and ordered pairs:", *check_packet())
    tests = [check_hits(b, h, j, rng) for b, h in [(5, 4), (19, 12)]
             for j in [7, 8, 9]]
    print("grids, identities, hits, joins, self-pairs:", len(tests),
          *map(sum, zip(*tests)))
    print("intervals, short, endpoint tests, splits:", *check_order(rng))
