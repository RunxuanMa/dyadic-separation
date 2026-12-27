"""Signed unit jumps at level four on the (-1,4) norm-47 orbit."""

from itertools import combinations
from signed import s, field, mod1

assert __debug__
z = (12 + s) / 47
K = 1 / (4 * z - 1)
theta = 47 / (4 * s)
mu = theta * (K - 1) - 4 * K
c = 47 * s / 128
L = 1 - 3 * z
d = 3 - 10 * z
a = (1 - z) / 4
b = (1 + z) / 4
p = field(".10")
S = {a, b, 1 - a, 1 - b}
P = {p, p + z, field(".18"), field(".32")}
P |= {1 - t for t in P}
data = {t: 1 for t in P}
data.update({t: -1 for t in S})
assert len(data) == 12 and sum(data.values()) == 4
knots = sorted([*data, *[mod1(t - z) for t in data]])
ties = {t for t in knots if knots.count(t) > 1}
assert ties == {p, 1 - p - z} and all(knots.count(t) == 2 for t in ties)
assert all(data[t] == data[mod1(t + z)] == 1 for t in ties)
points = sorted(set(knots))
assert len(points) == 22


def window(t):
    return sum(v for x, v in data.items() if mod1(x - t) < z) - 1


high = field(0)
for u, v in zip(points, points[1:] + [points[0] + 1]):
    assert v - u > field(".003")
    t = (u + v) / 2
    h = window(t)
    assert h in (0, 1)
    high += h * (v - u)
    if u in ties or v in ties or v == mod1(p - z):
        assert h == 0
assert high == 4 * z - 1
assert c * 4 * K * field(".00014") > field(".00211")
print(
    "cuts",
    len(points),
    "high",
    high.decimal(),
    "gain lower bound",
    (c * 4 * K * field(".00014")).decimal(),
)


def triple(X):
    for ys in combinations(sorted(X), 3):
        if all(y - x > z for x, y in zip(ys, ys[1:] + (ys[0] + 1,))):
            return True
    return False


assert not triple(S)
assert 0 < theta * L < 1 and 0 < theta * d < 1
assert 1 / theta - L < field(".024")
assert all(d < mod1(k * z) < 1 - d for k in range(1, 10) if k != 7)
rmax = (9 * theta - mu) / (1 - theta * d)
wmax = 4 * (11 + d * rmax)
assert rmax < field("109.48") and wmax < field("78.29")
assert c * (field(".40") * (field("109.48") - 4 * K) + field(".013") * (field("78.29") - 4 * K)) < field(
    "22.27"
)
print("ceilings", rmax.decimal(), wmax.decimal())
u = 7 * z - 2
assert 0 < u < field(".046") and 1 - 4 * u > 0
assert 7 - 110 * u > 0


def clipped_bound(r):
    M = 10 + d * r
    U = 7 - u * r
    return theta * (M + U - 1 - M * U * (1 - 4 * u) / 7) - r


assert theta * d * u * (1 - 4 * u) / 7 > 0
assert clipped_bound(65) < field("9.48") < mu and clipped_bound(110) < field("-6.73")
wm = 4 * (11 + d * 65)
loss = c * (field(".40") * (65 - 4 * K) + field(".013") * (wm - 4 * K))
assert loss < field("10.85") < field(188) / 16
print("clipped", [clipped_bound(r).decimal() for r in (65, 110)], loss.decimal())

M, k, A, B = 10, 7, 3, -2
cases = {}
total = 0
for j in range(1, 5):
    ds = 3 if k % 2 else 1
    for u in range(-19, 20):
        for v in range(-11, 12):
            if (u + M) % 2 or (v + k) % 2 or (M + k + u + v) % 4:
                continue
            dr = u * u + 3 * v * v - ds
            if dr > 357:
                continue
            assert dr >= 0 and dr % 4 == 0
            X = set()
            for m in (-1, 1):
                t = mod1((A + m * B + (u - m * v) * z) / 4)
                X |= {t, mod1(-t)}
            assert len(X) == 4
            if not dr:
                assert X == S
            if triple(X):
                rep = min(
                    tuple(sorted(X)), tuple(sorted(mod1(t + field(".5")) for t in X))
                )
                cases.setdefault(rep, set()).add((j, u, v, dr))
            total += 1
    M, k, A, B = (
        (2 * M + 3 * k) % 4,
        (M + 2 * k) % 4,
        (2 * A - 3 * B) % 4,
        (2 * B - A) % 4,
    )
assert (M, k, A, B) == (2, 3, 3, 2)
print(total, "offsets", len(cases), "triples")
for T, F in sorted(cases.items()):
    print([(str(t.a), str(t.b)) for t in T[:2]], sorted(F))
assert total == 324 and len(cases) == 2 and sum(map(len, cases.values())) == 16
for T, H in cases.items():
    if T[0] == (31 - 17 * s) / 188:
        assert T[1] == (59 + s) / 188 and min(d for j, u, v, d in H) == 272
    else:
        assert (
            T[0] == (11 - 3 * s) / 188
            and T[1] == (39 + 15 * s) / 188
            and min(d for j, u, v, d in H) == 188
        )
