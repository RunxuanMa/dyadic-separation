"""Horizontal translates in ThreeMinima. Decisions in Q(sqrt(3))."""

from signed import field, s, mod1

assert __debug__
z = (12 + s) / 47
delta = 7 * z / 2 - 1
a = (1 - z) / 4
tau = 12 * z - field("3.5")


def v(t):
    return mod1(2 * t) + 2 * mod1(2 * t + z) + mod1(2 * t + 2 * z) - 2


def cost(t, h):
    if h >= 0:
        return sum(v(t + j * z) for j in range(h))
    return -sum(v(t + j * z) for j in range(h, 0))


def affine(start, end, l, r):
    for i in range(l, r + 1):
        t = mod1(2 * start + i * z)
        assert 0 < t < 1 - 2 * (end - start)


C = cost(a, -1)
C12 = cost(a, 12)
affine(a, a + delta, -6, 0)
for u in [field(0), delta]:
    assert cost(a + u, -1) == C - 8 * u
    assert cost(a + u, -3) == 12 * (delta - 2 * u)
    assert 3 * z - field(".5") - a - u == a + (delta - u)
assert 0 < tau < delta / 2
affine(a, a + delta / 2 - tau, 0, 24)
for u in [field(0), delta / 2 - tau]:
    assert cost(a + u, 12) == C12 + 96 * u
assert C12 > 12 * tau
assert 4 * delta - 8 * tau > 4 * tau + field(".017")
assert field(".2785541654") < C12 < field(".2785541655")
print("C,C12", C.decimal(), C12.decimal())
print("tau, max second difference", tau.decimal(), (4 * tau).decimal())
