"""Integer intervals for a pair sharing a long edge. No external dependencies."""

from itertools import product
from math import isqrt

assert __debug__
S = 10**12


class I:
    def __init__(self, a, b=None):
        self.l = a
        self.r = a if b is None else b
        assert self.l <= self.r

    def __repr__(self):
        return str((self.l, self.r))

    def __neg__(self):
        return I(-self.r, -self.l)

    def __add__(self, v):
        if type(v) == int:
            v = I(v * S)
        return I(self.l + v.l, self.r + v.r)

    __radd__ = __add__

    def __sub__(self, v):
        return self + -v

    def __rsub__(self, v):
        return -self + v

    def __mul__(self, v):
        if type(v) == int:
            return I(self.l * v, self.r * v) if v >= 0 else I(self.r * v, self.l * v)
        c = (self.l * v.l, self.r * v.r, self.l * v.r, self.r * v.l)
        return I(min(c) // S, -(-max(c) // S))

    __rmul__ = __mul__

    def __truediv__(self, v):
        if type(v) == int:
            v = I(v * S)
        assert v.l > 0
        return I(
            self.l * S // (v.r if self.l >= 0 else v.l),
            -(-self.r * S // (v.r if self.r <= 0 else v.l)),
        )

    def __rtruediv__(self, v):
        return I(v * S) / self

    def root(self):
        return I(isqrt(max(0, self.l) * S), isqrt(self.r * S) + 1)


one = I(S)
s = (3 * one).root()
D = I(1047197551196, 1047197551197)
eta = 116 * one / 100
lm0 = 3 * one / 2 / D - eta


def atan(v):
    # Two half-angle steps. v>=0 up to roundoff.
    for i in range(2):
        v = v / (1 + (1 + v * v).root())
    assert -S // 3 <= v.l and v.r <= S // 3
    z = -v * v
    b = one / 29
    for i in range(27, 0, -2):
        b = b * z + one / i
    # The signed Taylor remainder is smaller than one scale unit before multiplying by four.
    return 4 * (v * b + I(-1, 1))


def angleB(x):
    r = (4 - x * x).root()
    return 2 * atan((s * x - r) / (x + s * r))


def height(a, b, c):
    # 4 times area, using independent concavity in the three squares
    r = (a * a, b * b, c * c)
    lo = min(
        4 * x * y - (x + y - z) ** 2 for x, y, z in product(*[(t.l, t.r) for t in r])
    )
    u, v, w = r
    hi = 4 * u.r * v.r - max(0, u.l + v.l - w.r, w.l - u.r - v.r) ** 2
    if hi < 0:
        return None
    return I(isqrt(max(0, lo)), isqrt(hi) + 1)


def parameters(c, j):
    if j == 0:
        m = 4 * one / 100
        k = (c - s) * 117 / 100
        dk = 117 * one / 100
    elif j == 1:
        m = 3 * one / 10
        k = (c - 18 * one / 10) * 167 / 100
        dk = 167 * one / 100
    else:
        m = 48 * one / 100
        dk = 28 * one / 10 if j == 2 else I(0)
        k = 3 * one / 4 - m * D + (c - 2) * dk
    if j == 3:
        return lm0, I(0), m, k, dk
    x = lm0 + (c - 2) * 145 / 100
    return (
        I(max(0, x.l), max(0, x.r)),
        I(0 if x.l < 0 else 145 * S // 100, 0 if x.r < 0 else 145 * S // 100),
        m,
        k,
        dk,
    )


def vals(a, b, c, j, h):
    la, dl, mu, k, dk = parameters(c, j)
    ba = angleB(a)
    bb = angleB(b)
    A = 2 * atan(h / (2 * a * c + a * a + c * c - b * b))
    G = 2 * atan(h / (2 * b * c + b * b + c * c - a * a))
    E = (s * h - 3) / 4
    t = G + (bb - D) / 2
    r = A + G + (ba + bb) / 2 - D
    L0 = E + eta * (D - A - G + (ba + bb) / 2)
    L1 = E + eta * (D / 2 - A + bb - ba / 2)
    return (
        L1 - la * t,
        L0 - mu * r - k,
        E - mu * r + k,
        L0 + eta * D - (c - 1) * 149 / 100,
    )


def grads(a, b, c, j, h):
    la, dl, mu, k, dk = parameters(c, j)
    t = I(0)
    if dl.r > 0:
        # Only needed for the derivative of lambda times t. A coarse bound suffices on wide cells.
        t = I(-S, 2 * S)
        if max(z.r - z.l for z in [a, b, c]) <= S // 10:
            G = 2 * atan(h / (2 * b * c + b * b + c * c - a * a))
            t = G + (angleB(b) - D) / 2

    def dir(u):
        x, y, z = ((a, b, c)[(u + i) % 3] for i in range(3))
        E = s * x * (y * y + z * z - x * x) / (2 * h)
        da = 2 / (4 - a * a).root() if u == 0 else I(0)
        db = 2 / (4 - b * b).root() if u == 1 else I(0)
        A = (
            2 * b / h
            if u == 1
            else (
                (z * z - b * b - x * x) / (x * h)
                if u == 0
                else (a * a - b * b - c * c) / (c * h)
            )
        )
        G = (
            2 * a / h
            if u == 0
            else (
                (c * c - a * a - b * b) / (b * h)
                if u == 1
                else (b * b - a * a - c * c) / (c * h)
            )
        )
        J = A + G + (da + db) / 2
        L0 = E + eta * (-A - G + (da + db) / 2)
        L1 = E + eta * (-A + db - da / 2)
        dc = int(u == 2)
        return (
            L1 - la * (G + db / 2) - dl * t * dc,
            L0 - mu * J - dk * dc,
            E - mu * J + dk * dc,
            L0 - dc * (149 * one / 100),
        )

    return list(zip(*(dir(i) for i in range(3))))


def check(lo, hi, j):
    a, b, c = tuple(I(x, y) for x, y in zip(lo, hi))
    h = height(a, b, c)
    if h is None:
        return 1
    Y = h / (2 * c)
    if (Y * Y + 4 / (c * c)).r < S:
        return 1
    if Y.r <= S // 100:
        return 2
    if h.l < S // 100:
        return 0
    g = grads(a, b, c, j, h)
    sample = {}
    for i, v in enumerate(g):
        if j == 0 and i <= 2 and lo == (S, S, s.l) and all(w.l > 0 for w in v):
            continue
        if (
            j in (2, 3)
            and (hi[2] if j == 2 else lo[2]) == 2 * S
            and (v[2].r < 0 if j == 2 else v[2].l > 0)
        ):
            if i in [0, 1] and hi[0] == s.r and lo[1] == S and v[0].r < 0 < v[1].l:
                continue
            if i == 1 and hi[1] == s.r and lo[0] == S and v[1].r < 0 < v[0].l:
                continue
        mid = tuple(
            l if z.l >= 0 else r if z.r <= 0 else (l + r) // 2
            for l, r, z in zip(lo, hi, v)
        )
        if mid not in sample:
            x, y, z = map(I, mid)
            sample[mid] = vals(x, y, z, j, height(x, y, z))
        loss = sum(
            min(0, w.l * (r - t), w.r * (l - t)) for w, l, r, t in zip(v, lo, hi, mid)
        )
        if sample[mid][i].l * S + loss <= 0:
            return 0
    return 3


def run():
    cuts = [s.l, 185 * S // 100, 197 * S // 100, 2 * S, 21 * S // 10]
    for j in range(4):
        st = [((S, S, cuts[j]), (s.r, s.r, cuts[j + 1]), 0)]
        count = [0] * 4
        depth = 0
        while st:
            lo, hi, d = st.pop()
            depth = max(depth, d)
            ok = check(lo, hi, j)
            count[ok] += 1
            if ok:
                continue
            assert d < 100, (lo, hi, j)
            k = max(range(3), key=lambda i: hi[i] - lo[i])
            m = (hi[k] + lo[k]) // 2
            assert lo[k] < m < hi[k]
            st.extend(
                [
                    (lo, hi[:k] + (m,) + hi[k + 1 :], d + 1),
                    (lo[:k] + (m,) + lo[k + 1 :], hi, d + 1),
                ]
            )
        print(j, count, depth, flush=True)


if __name__ == "__main__":
    run()
