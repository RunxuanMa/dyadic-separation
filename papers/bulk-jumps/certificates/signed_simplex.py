"""Total order and three types of exact T-links on the D=47 signed simplex."""

from collections import Counter
from signed import field, mod1, s

assert __debug__
z = (12 + s) / 47
a = (1 - z) / 4
b = (1 + z) / 4
c = z - a
delta = 7 * z / 2 - 1
half = field(".5")
L = 1 - 3 * z
assert 0 < c - delta < c < z / 2 < a < a + delta < b - delta
assert 0 < b - z and 2 * c - delta == half - z
assert 2 * a + z < 1 and a + z < half
assert 2 * L < z and b - a < z - L
assert 2 * (47 / (4 * s)) * L > 1
S = [a, b, 1 - a, 1 - b]
# Leave the short unused interval first or second in the complementary arc.
for t in S:
    assert any(
        all(L + field(".01") < mod1(v - t - j * z) < 1 - field(".01") for v in S)
        for j in (1, 2)
    )


def configuration(r):
    u1, d1, u2, d2, d0 = r
    assert min(r) >= 0 and sum(r) == delta
    x, y = c - u1 - d1, a + u1
    Y, X = b - u2, half - c + u2 + d2
    assert 0 < x < y < Y < X < half
    assert z - x - y == d1 and z + Y + X - 1 == d2 and z + x - X == d0
    return x, y, Y, X


def table(r):
    u1, d1, u2, d2, d0 = r
    x, y, Y, X = configuration(r)
    return [
        (Y - z, b - z, u2),
        (X - z, x, d0),
        (a, y, u1),
        (1 - X - z, Y, d2),
        (b, 1 - b - z, L / 2),
        (1 - Y - z, X, d2),
    ]


def check(r):
    x, y, Y, X = configuration(r)
    pos = [xx for t in [x, y, Y, X] for xx in [t, 1 - t]]
    cuts = table(r)
    cuts += [
        (p + half, q + half, d) for p, q, d in table([r[2], r[3], r[0], r[1], r[4]])
    ]
    assert Counter(p for p, _, _ in cuts) == Counter([mod1(t - z) for t in pos] + S)
    assert Counter(q for _, q, _ in cuts) == Counter([mod1(t - z) for t in S] + pos)
    assert cuts[0][0] > 0 and cuts[-1][1] < 1
    for i, (p, q, d) in enumerate(cuts):
        assert q - p == d
        if i < 11:
            gap = cuts[i + 1][0] - q
            if i in (3, 4, 9, 10):
                assert gap == (r[2] if i < 5 else r[0])
            else:
                assert gap > field(".016")
    assert sum(d for _, _, d in cuts) == 4 * z - 1
    return pos, cuts


# Endpoints, lengths and asserted differences are affine throughout the simplex.
for j in range(5):
    check([delta * int(i == j) for i in range(5)])
for zeros in [(), (1,), (3,), (4,)]:
    r = [delta * int(i not in zeros) / (5 - len(zeros)) for i in range(5)]
    pos, cuts = check(r)
    events = sorted(set(t for p, q, _ in cuts for t in [p, q]))

    def level_after(t):
        return sum(0 < mod1(p - t) <= z for p in pos) - sum(
            0 < mod1(p - t) <= z for p in S
        )

    def level_before(t):
        return sum(mod1(p - t) < z for p in pos) - sum(mod1(p - t) < z for p in S)

    for p, q in zip(events, events[1:] + [events[0] + 1]):
        m = mod1((p + q) / 2)
        assert (
            level_before(m)
            == level_after(m)
            == 1 + sum(lo < m < hi for lo, hi, _ in cuts)
        )
    links = [p for p in pos if mod1(p + z) in pos]
    assert len(links) == 2 * len(zeros)
    for i in zeros:
        x, y, Y, X = configuration(r)
        m = {1: 1 - x, 3: Y, 4: x}[i]
        assert m in links and level_before(m) == level_before(mod1(m - z)) == 1
    print("face", zeros, "events", len(events), "links", [p.decimal() for p in links])


# Check the finite start and end conventions at a vacancy on actual grids.
def floor_at(t, N):
    bot, top = 0, N
    while top - bot > 1:
        mid = (bot + top) // 2
        if t * N >= mid:
            bot = mid
        else:
            top = mid
    return bot


def finite(j, M, k):
    N = 2 * M * k
    Lp = pow(k, -1, M)
    T = 2 * Lp * k - 1
    assert T * T % N == 1
    ii, ll = min(
        (
            (i, l)
            for i in [M // 2, M // 2 + 1]
            for l in [k // 2, k // 2 + 1]
            if (i + l) % 2 == 0
        ),
        key=lambda t: (2 * t[0] - M) ** 2 + 3 * (2 * t[1] - k) ** 2,
    )
    h = ((Lp * k * ii) + (1 - Lp * k) * ll) % N
    holes = {h, T * h % N, -h % N, -T * h % N}
    assert len(holes) == 4
    assert all(any(-1 < field(n) - t * N < 1 for t in S) for n in holes)
    for face in [-1, 1, 3, 4]:
        rr = [delta * int(i != face) / (4 if face >= 0 else 5) for i in range(5)]
        x, y, Y, X = [floor_at(t, N) for t in configuration(rr)]
        m = None
        if face == 1:
            m = N - x - 1
            y = (m + T) % N
        if face == 3:
            m = Y
            X = N - 1 - m - T
        if face == 4:
            m = x
            X = x + T
        pos = [x, y, Y, X]
        pos += [N - 1 - t for t in pos]
        assert len(set(pos)) == 8
        for bits in range(4):
            hi = [h - (bits & 1), T * h % N - (bits >> 1)]
            neg = hi + [N - 1 - t for t in hi]
            assert all(t in holes or t + 1 in holes for t in neg)
            assert len(set(neg + pos)) == 12

            def height(t, w):
                return (
                    sum((u - t) % N < w for u in pos)
                    - sum((u - t) % N < w for u in neg)
                    - 1
                )

            for w in [T, T + 1]:
                assert all(
                    height(t + dv, w) in (0, 1)
                    for t in neg + pos
                    for dv in (0, 1, -w, 1 - w)
                )
            if m is not None:
                assert (m + T) % N in pos
                for idx in range(4):
                    assert height(m - idx, T) == height(m - T - idx, T) == 0

            for u in holes:
                assert height(u - 1, T + 1) == height(u - T, T + 1) == 0
                assert T * (u - 1) % N == (T * u - T) % N
    print("finite j", j, "N", N, "four faces x four signs OK")


M, k = -1, 4
for j in range(1, 10):
    M, k = 2 * M + 3 * k, M + 2 * k
    if j >= 3:
        finite(j, M, k)
