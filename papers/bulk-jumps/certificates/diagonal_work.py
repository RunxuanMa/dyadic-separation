"""Integer intervals for a short path from the physical center, TwoOpen.md."""

from math import isqrt
from itertools import product

assert __debug__
S = 10**36


class Box:
    def __init__(self, a, b=None):
        self.l, self.h = (a * S, a * S) if b is None else (a, b)
        assert isinstance(self.l, int) and isinstance(self.h, int) and self.l <= self.h

    def ends(self):
        return self.l, self.h

    def __neg__(self):
        return Box(-self.h, -self.l)

    def __add__(self, v):
        if not isinstance(v, Box):
            v = Box(v)
        return Box(self.l + v.l, self.h + v.h)

    __radd__ = __add__

    def __sub__(self, v):
        return self + -v

    def __rsub__(self, v):
        return -self + v

    def __mul__(self, v):
        if not isinstance(v, Box):
            v = Box(v)
        a = [i * j for i, j in product(self.ends(), v.ends())]
        return Box(min(a) // S, -(-max(a) // S))

    __rmul__ = __mul__

    def __truediv__(self, v):
        if not isinstance(v, Box):
            v = Box(v)
        if v.h < 0:
            return (-self) / (-v)
        assert v.l > 0
        a = [(i * S, j) for i, j in product(self.ends(), v.ends())]
        return Box(min(i // j for i, j in a), -min(-i // j for i, j in a))

    def __rtruediv__(self, v):
        return Box(v) / self

    def sqrt(self):
        assert self.l >= 0
        return Box(isqrt(S * self.l), isqrt(S * self.h) + 1)

    def asinh(self):
        # asinh y = 2 asinh(y/sqrt(2(1+sqrt(1+y*y)))).
        y = self
        m = 1
        while max(-y.l, y.h) * 4 > S:
            y = y / ((1 + (1 + y * y).sqrt()) * 2).sqrt()
            m *= 2
        u = y / (1 + (1 + y * y).sqrt())
        assert 8 * max(-u.l, u.h) < S
        # 2 atanh u. Tail bounded by 4/8**49 < 1/S.
        a = u
        v = Box(0)
        for j in range(24):
            v += a / (2 * j + 1)
            a = a * u * u
        return m * (2 * v + Box(-1, 1))


s = Box(3).sqrt()
t = Box(1) / 2
end = Box(1741) / 250  # 6.964
cuts = [
    Box(0),
    t,
    s * t,
    t + 1,
    t + 2,
    s * (t + 1),
    t + 3,
    s * (t + 2),
    t + 4,
    t + 5,
    s * (t + 3),
    t + 6,
    end,
]


def integral(a, b, x0, y0, u, v):
    # Integrate (y*hypot(x,y)+x*x*asinh(y/x))/2, x=x0+ut, y=y0+vt.
    A = u * u + v * v
    tc = -(u * x0 + v * y0) / A
    p = x0 + u * tc
    q = y0 + v * tc
    B = p * p + q * q
    C = v * x0 - u * y0
    assert B.l > 0

    def anti(z):
        w = z - tc
        x = x0 + u * z
        y = y0 + v * z
        r = (A * w * w + B).sqrt()
        if x.l <= 0:
            # Direct bound at possible zero, x^3 asinh(y/x) <= x^2 |y|.
            assert max(-x.l, x.h) < 10**12 and max(-y.l, y.h) < 2 * S
            first = Box(-1, 1)
        else:
            first = x * x * x * (y / x).asinh()
        I0 = (A.sqrt() * w / B.sqrt()).asinh() / A.sqrt()
        I1 = r / A
        I2 = (w * r - B * I0) / (2 * A)
        I3 = (w * w * r - 2 * B * I1) / (3 * A)
        return (
            first / (6 * u)
            + (q * A * I2 + q * B * I0 + v * A * I3 + v * B * I1) / 2
            - C * (p * p * I0 + 2 * p * u * I1 + u * u * I2) / (6 * u)
        )

    return anti(b) - anti(a)


def evaluate():
    z = Box(0)
    for a, b in zip(cuts, cuts[1:]):
        assert a.h < b.l
        i = (t + (a + b) / (2 * s)).l // S
        j = (t + (a + b) / 2).l // S
        assert (t + a / s - i).l >= -100 and (t + b / s - i).h <= S + 100
        assert (t + a - j).l >= 0 and (t + b - j).h <= S
        for sx, sy in product([1, -1], repeat=2):
            x = t - i * sx
            y = t - j * sy
            u = sx / s
            v = Box(sy)
            z += 4 * sx * integral(a, b, x, y, u, v) / s
            z += 4 * sy * integral(a, b, y, x, v, u) / 3
    assert -216164 * S < z.l * 10**9 <= z.h * 10**9 < -216163 * S
    print(z.l, z.h, S)


if __name__ == "__main__":
    evaluate()
