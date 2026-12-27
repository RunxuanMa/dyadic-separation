"""Check UnitShift's parity quotient and LostLeading's rotation constants."""

from collections import Counter
from signed import field, s

assert __debug__


def square(i, j, M, k):
    color = (i + j) % 2
    return [(a, b) for a in range(M + 1) for b in range(k + 1) if (a + b) % 2 == color]


def check(M, k):
    L = pow(k, -1, M)
    H, n0 = k * L, M * k
    X = square(0, 0, M, k)
    assert 2 * len(X) == (M + 1) * (k + 1)
    assert H % M == 1 and H % k == 0
    for m in range(2 * n0):
        i, j = m % M, m % k
        ix, iy = m % (2 * M), m % (2 * k)
        sx, sy = (1 if ix < M else -1), (1 if iy < k else -1)
        ox, oy = min(ix, 2 * M - ix), min(iy, 2 * k - iy)
        folded = Counter((sx * (ox - a), sy * (oy - b)) for a, b in X)
        quotient = Counter((i - a, j - b) for a, b in square(i, j, M, k))
        assert folded == quotient
        assert (i == 0) == (ox == 0 or ox == M)
        assert (j == 0) == (oy == 0 or oy == k)
    corners = []
    for i in [-1, 0]:
        for j in [-1, 0]:
            m = (i * H + j * (1 - H)) % n0
            pair = [0, 0]
            for h in [0, 1]:
                for l in [0, 1]:
                    x, y = i + h, j + l
                    sign = (-1) ** (h + l)
                    pair[0] -= sign * x * (1 + (y == 0))
                    pair[1] -= sign * y * (1 + (x == 0))
            corners.append((m, *pair))
    assert corners == [(n0 - 1, -1, -1), (n0 - H, 1, -1), (H - 1, -1, 1), (0, 1, 1)]
    print("quotient", M, k, "all signed displacement lists and corner jumps OK")


for M, k in [(10, 7), (7, 4), (41, 24), (26, 15)]:
    check(M, k)


z = (12 + s) / 47
a = (1 - z) / 4
c = z - a
delta = 7 * z / 2 - 1
lam = 2 + s
assert 0 < (1 - 3 * z) / 4 < field(".031") < 3 * delta / 2
assert field(".55") * lam < field("2.06")
assert field(".1") * lam < 1
assert field("1.1") * lam < 3 * (lam - field(".3"))
assert lam - field(".3") > 2 + field(1) / 24
assert field(".2") * 17 / 24 / (2 * lam) > field(".018")
assert 7 / field(24) < field(".3") and 1 / field("3.7") < field(".3")
assert 7 * z - 2 == 2 * delta and 24 * z - 7 == 2 * delta / lam
for h in range(1, 16, 2):
    for n in range(-1, 7, 2):
        assert h * z - n < 0 or h * z - n > field(".20")


def frac(y):
    while y < 0:
        y += 1
    while y >= 1:
        y -= 1
    return y


def G(y):
    return frac(2 * a + 2 * y) + frac(2 * a + 2 * y + z) - 1


# Direct accumulated values on both ends and at the reflection point.
q0, p0, q, p = 4, 1, 7, 2
scale = delta
for l in range(6):
    eps = (q * z - p) / 2
    assert eps == scale
    scale /= lam
    bound = field(".031") if l == 0 else field(".55") * lam * eps
    starts = [field(0), eps / 2, bound]
    totals = [field(0)] * len(starts)
    shift = field(0)
    for i in range(1, q + 1):
        shift = frac(shift - z / 2)
        for r, begin in enumerate(starts):
            totals[r] -= G(begin + shift)
    assert totals == [2 * eps - 4 * q * (v - eps / 2) for v in starts]
    print("rotation", q, p, "eps", eps.decimal())
    q0, p0, q, p = q, p, 4 * q - q0, 4 * p - p0
