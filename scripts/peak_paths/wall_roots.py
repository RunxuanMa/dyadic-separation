"""Integer and rational checks for wall forces for n >= 120.
All lengths here are scaled so separation is at least one.
"""

from fractions import Fraction as Q
from math import isqrt

M = 10**6


def dense():
    assert (Q(55, 3) - 1) ** 2 > 300
    for j in range(5):
        c = Q(3, 55)
        pos = Q(1, 2) * c * (120 - 16 - 1 / c) ** 2 / (16 - j)
        neg = 0
        for i in range(1, 35):
            a = Q(6 * (i - 2), 13)
            neg += 1 / max(Q(1), a / 2, a - j - 1 if j < 4 else Q(0))
        assert (c * (120 - 16) - 1) ** 2 + (15 - j) ** 2 < (16 - j) ** 2
        assert pos - neg > Q(3, 10)
        print("dense", j, pos * 1000 // 1, -((-neg * 1000) // 1))


def spans(k=64, top=800):
    out = []
    for i in range(1, k + 1):
        # w=i/k. Use a lower square root and an upper area coefficient.
        h = isqrt((k * k - i * i) * M * M) // k
        out.append(
            [
                max(j * h, 1000 * M * (k * j - i) // (1000 * k + 1155 * i))
                for j in range(top - 1)
            ]
        )
    return out


def up_root(n):
    r = isqrt(n)
    return r + int(r * r < n)


def adverse(data, n, H=None):
    # Returns a bound on sqrt(1+(1-y/L)^2) times the adverse force.
    K = 40
    hi = 0
    for j in range(K // 2 if H is not None else 1):
        y = -(-(j + 1) * H // K) if H is not None else 0
        b = 0
        for row in data:
            for d in row[: n - 1]:
                if H is not None and d > H:
                    break
                r = max(M, d // 2, d - y if H is not None else 0)
                b += -(-M * M // r)
        hi = max(hi, b * up_root(M * M * (K * K + (K - j) ** 2)))
    return Q(hi, M * M * K * len(data))


def packing(a, b, L):
    # Use an a-site to b-site sample of this 4u-site test.
    u = (b + 3) // 4
    step = 866026
    assert step**2 * 4 >= 3 * M * M
    choices = []
    for j in range((L - M) // (2 * step) + 1):
        y = j * step
        for x in range(j % 2 * M // 2, (L - M) // 2 + 1, M):
            choices.append((x + y - 3 * isqrt(x * x + y * y) // 5, x, y))
    pts = [(x, y) for _, x, y in sorted(choices)[:u]]
    assert len(pts) == u and all(2 * max(z) <= L - M for z in pts)
    # Distance sum from one quadrant to all four, rounded down.
    B = 0
    for x, y in pts:
        for r, c in pts:
            s = (x - r) ** 2
            t = (L - x - r) ** 2
            p = (y - c) ** 2
            q = (L - y - c) ** 2
            B += isqrt(s + p) + isqrt(s + q) + isqrt(t + p) + isqrt(t + q)
    return Q(B * (a - 1), 2 * L * a * u * (4 * u - 1))


def upper(q):
    assert 0 <= q < Q(49, 100)
    return Q(1, 4) + Q(707107, M) * q * (1 - q)


def sparse():
    data = spans()
    # Consecutive blocks [a,b] of populations. For the first blocks,
    # also split the ratio L / sqrt(15 n / 8).
    a = 120
    for b in (
        120,
        124,
        128,
        136,
        144,
        160,
        192,
        240,
        252,
        272,
        304,
        368,
        480,
        656,
        799,
    ):
        cuts = [100, 103, 113, 150] if b <= 240 else [100]
        slack = Q(1)
        for c, d in zip(cuts, cuts[1:] + [None]):
            l = isqrt(15 * a * M * M * c * c // 80000)
            h = isqrt(15 * b * M * M * d * d // 80000) + 1 if d is not None else None
            g = Q(M, l) + adverse(data, b, h) / a
            margin = packing(a, b, l) - upper(g)
            slack = min(slack, margin)
        print("sparse", a, b, "gap x 10^6", slack * M // 1)
        assert slack > Q(1200, M)
        a = b + 1
    assert a == 800
    # For all larger n use a decreasing average of the first 799 terms.
    v = Q(M, isqrt(1500 * M * M)) + adverse(data, 800) / 799
    print("tail mean", -(-v * M // 1), "tail score", -(-upper(v) * M // 1))
    assert upper(v) < Q(289, 1000)


def grids():
    r = Q(1414213, M)
    R = Q(1414214, M)
    assert r * r < 2 < R * R
    assert 3 * 1155**2 > 4 * 1000**2
    A = (2 + r) / 8
    B = r / 24
    u = Q(2738, 1000)
    assert u * u < Q(15, 2)
    assert Q(799, 800) * (A - (A - B) / u) > Q(292, 1000)
    # Empty-corner comparison.
    t = Q(1633, 1000)
    assert t * t > Q(8, 3)
    assert (Q(119, 120) - t / 4) / 2 > 3 * R / 16
    for n, m in [(120, 6), (144, None)]:
        if m is None:
            lo = (1 - Q(1, n)) * (A - (A - B) / 6)
        else:
            lo = (1 - Q(1, n)) * (A - (A - B * (m + 1) / m) * Q(4 * (m - 1), n))
        assert lo > R / 4 + 3 * R / (4 * n)
    print("square grids and corner strip checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    dense()
    grids()
    sparse()
