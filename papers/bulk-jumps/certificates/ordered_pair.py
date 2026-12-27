"""Verify the coefficients of the two primitive sums in ordered_pair.cpp."""

from math import isqrt
from itertools import product

assert __debug__
S = 10**32
scale = 2**52


class Box:
    def __init__(self, a, b=None):
        self.l, self.u = (a * S, a * S) if b is None else (a, b)
        assert isinstance(self.l, int) and self.l <= self.u

    def __neg__(self):
        return Box(-self.u, -self.l)

    def __add__(self, b):
        if not isinstance(b, Box):
            b = Box(b)
        return Box(self.l + b.l, self.u + b.u)

    __radd__ = __add__

    def __sub__(self, b):
        return self + -b

    def __rsub__(self, b):
        return -self + b

    def ends(self):
        return self.l, self.u

    def __mul__(self, b):
        if not isinstance(b, Box):
            b = Box(b)
        z = [a * c for a, c in product(self.ends(), b.ends())]
        return Box(min(z) // S, -(-max(z) // S))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if not isinstance(b, Box):
            b = Box(b)
        assert b.l > 0
        z = [(a * S, c) for a, c in product(self.ends(), b.ends())]
        return Box(min(a // c for a, c in z), -min(-a // c for a, c in z))

    def __rtruediv__(self, b):
        return Box(b) / self

    def absmax(self):
        return max(abs(a) for a in self.ends())

    def inside(self, b):
        return b.l < self.l and self.u < b.u


def coefficient(M, k, Z):
    N = 2 * M * k
    r = isqrt((M * M + k * k) * S * S)
    s = Box(r, r + 1)
    v, h = k / s, M / s
    B = v * (2 * v - 1)
    d, F, E = Box(4) / N, Box(4 * (Z - 1)) / N - 1, Box(4 * Z) / N - 1
    t = Box(1) / 2
    X, A = Box(57 * S // 100, 59 * S // 100), Box(58 * S // 10, 61 * S // 10)
    for i in range(20):
        D, R = 1 / (4 * v * v) + X * X, 1 / (4 * v * v) - X * X
        q = (t - F) * D - d * R
        w = d * (t + h * X) + F * (t - h * X)
        L = (d * d + F * F) * D + 2 * d * F * R
        X1 = (t + B * A * q) / h
        A1 = (
            1
            + v * A * w
            - t * v * B * (A * A * L - (1 - A * E) * (1 - A * E) / (v * v))
        ) / E
        if i == 0:
            assert X1.inside(X) and A1.inside(A)
            gx = B * A * 2 * X * (t - F + d) / h
            ga = B * q / h
            fx = (v * A * h * (d - F) - v * B * A * A * X * (d - F) * (d - F)) / E
            fa = (v * w - v * B * (A * L + (1 - A * E) * E / (v * v))) / E
            assert 2 * (gx.absmax() + 16 * ga.absmax()) < S
            assert 2 * (fx.absmax() + 16 * fa.absmax()) < 16 * S
        X, A = X1, A1
    z = 2 * v * X * scale
    b = (z.u + z.l + S) // (2 * S)
    assert (b - 1) * S < z.l <= z.u < (b + 1) * S
    return b


if __name__ == "__main__":
    M, k, G, R = 10, 7, 3, -2
    for j in range(1, 8):
        assert G * k + R * M == 1 and 3 * k * k - M * M == 47
        if j >= 3:
            print(j, M, k, 2 * G * k, coefficient(M, k, 2 * G * k))
        M, k, G, R = 2 * M + 3 * k, M + 2 * k, 2 * G - 3 * R, 2 * R - G
