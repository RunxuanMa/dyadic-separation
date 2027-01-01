"""Integer checks for ChannelSquare §§2–4 and ChannelExit §§2,4.
Coordinates count half-steps. No packages or external data are needed.
"""
from fractions import Fraction
from collections import Counter
from itertools import product


def require(ok, *case):
    if not ok:
        raise AssertionError(case)


def reach(z, t, x):
    # All walks first left then right from a gate, allowing either leg to vanish.
    return abs(z - t) <= x <= z + t and (x - z - t) % 2 == 0


def check_routes(counts):
    for z in range(49):
        for t in range(1, 49):
            explicit = {z + t - 2 * k for k in range(min(t, z) + 1)}
            for x in range(98):
                require((x in explicit) == reach(z, t, x), z, t, x)
                counts["gate positions"] += 1
            for x in explicit:
                left = (z + t - x) // 2
                right = t - left
                require(z - left >= 0 and z - left + right == x, z, t, x)
                counts["turns"] += 1


def check_blocks(counts):
    # Total time T can be odd. 2L+2H >= T+10 leaves rounding room.
    # x=0 and x=L are omitted, as are the central and outer time layers.
    for T in range(18, 53):
        for H in range(4, (T - 1) // 2 + 1):
            for L in range(max(5, (T + 11) // 2 - H), T + 1):
                for z in range(T + 1):
                    near = 2 * z <= T
                    sign = -1 if near else 1
                    choices = [t for t in range(1, T)
                               if 0 < sign * (2 * t - T) < 2 * H]
                    t = min(choices, key=lambda u: abs(u - z))
                    x = abs(t - z) or 2
                    require(0 < x < L and reach(z, t, x), T, L, H, z, x, t)
                    counts["block readings"] += 1
        for parity in (0, 1):
            for a in range(parity, T, 2):
                for b in range((T + parity) % 2, T - a, 2):
                    # 0 denotes the lower level, 1 the upper. Both possible at equality.
                    lower = int(2 * a > T)
                    upper = int(2 * b <= T)
                    require(lower <= upper, T, parity, a, b)
                    counts["gate pairs"] += 1
                    counts["equal-level pairs"] += int(lower == upper)
        for z in range(T + 1):
            for t in range(max(2, T // 3), (T + 1) // 2):
                x = min(range(abs(z - t), z + t + 1, 2), key=lambda r: abs(2 * r - T))
                require(abs(2 * x - T) <= T - 2 * t + 2, T, t, z, x)
                counts["central readings"] += 1
    # At L+H<D, the near origin cannot always see either flat block.
    require(not any(reach(0, t, x) for t in range(7, 14) for x in range(1, 6)))


def uv(p):
    # Unconstrained test values for a signed identity, not a feasible packing.
    x, y = p
    return (7 * x * y + 3 * x + 4 * y * y) % 37 - 16, (11 * x * x - x * y + y) % 41 - 14


def projection(p, slope):
    u, v = uv(p)
    return v + slope * u


def leg(p, slope, n):
    q = (p[0] + slope * n, p[1] + n)
    total = projection(q, slope) - projection(p, slope)
    return q, total


def check_detours(counts):
    for M, parity in product(range(25, 90), (0, 1)):
        B = (M + 30, -M)
        Z, original_lower = leg(B, -1, M)
        for k in range(8, min(25, (M - 1) // 2) + 1):
            ii = [i for i in range(k, 2 * k + 1) if (i - M + parity) % 2 == 0]
            jj = [j for j in range((k + 1) // 2, k + 1) if (j + parity) % 2 == 0]
            require(len(ii) * 2 >= k and len(jj) * 8 >= k, k, M, parity)
            lines = set()
            for j in jj:
                end, original_upper = leg(Z, 1, j)
                lines.add(sum(end))
                for i in ii:
                    I, d1 = leg(B, -1, i)
                    J, d2 = leg(I, 1, j)
                    T, d3 = leg(J, -1, M - i)
                    require(T == end and sum(J) == sum(end), M, i, j)
                    require((I[1] + parity) % 2 == (T[1] + parity) % 2 == 0)
                    require((J[1] + parity) % 2 == parity)
                    # Compare Q(T)-Q(B) and then P(Z)-Q(Z) by both routes.
                    gain = d1 + d2 + d3 + 2 * uv(I)[0] - 2 * uv(J)[0]
                    require(gain == projection(T, -1) - projection(B, -1))
                    require(2 * uv(Z)[0] ==
                            gain + 2 * uv(T)[0] - original_lower - original_upper)
                    counts["detours"] += 1
            require(len(lines) == len(jj))
            counts["line families"] += 1


def check_load(counts):
    # Express lengths and forces in units of sqrt(3), leaving rational numbers.
    for d, b, r in product(range(1, 101), range(1, 5), range(1, 4)):
        y = Fraction(d, 1000)  # epsilon / sqrt(3)
        S = 1 + y
        cost = b * y * (1 + y / 2)
        require(cost == b * (S**2 - 1) / 2)
        require(cost + b * S**2 / 2 == b * (2 * S**2 - 1) / 2)
        z = r * (1 - 1 / S) / 2
        require(b * S**2 * z == b * r * S * (S - 1) / 2)
        counts["force identities"] += 1


if __name__ == "__main__":
    counts = Counter()
    for test in (check_routes, check_blocks, check_detours, check_load):
        test(counts)
    for name in sorted(counts):
        print(f"{name}: {counts[name]}")
