"""Two constrained single-site minima and the full order-four jump for D=47."""

from signed import field, s
from three_minima import z, tau, delta, a
from math import isqrt
from fractions import Fraction as Fr

c = z - a
lo = field(".25") - z / 2
hi = z / 2
d = 2 - s
w = d * d
rho = 1 - 2 * d
R = (s - 1) / 2
assert c - lo == delta / 2
assert 2 * (c + tau * R) == 9 - 30 * z and 2 * (a + tau * R) == 10 - 33 * z
assert 2 * tau * s == 12 - 41 * z and tau == d * delta
assert 4 * delta * 47 * (4 * s - 1) / 32 == 47 * d / 16
margin = field(".000001")


def floor(x):
    p = x.b.numerator
    u = (
        x.a + Fr(isqrt(3 * p * p) * (1 if p >= 0 else -1), x.b.denominator)
    ).__floor__()
    return u + int(x >= u + 1) - int(x < u)


def frac(x):
    return x - floor(x)


def vm(t):
    return frac(t * 2) + 2 * frac(t * 2 + z) + frac(t * 2 + 2 * z) - 2


def initial(rate, bound=500):
    radius = field(".029") * tau
    live = [(p, q, field(0), field(0)) for p, q in [(lo, c - radius), (c + radius, hi)]]
    count = 0
    for g in range(1, bound + 1):
        for sign in (1, -1):
            j = sign * g
            i = g - 1 if sign > 0 else -g
            center = frac(j * z)
            terms = [frac(-(2 * i + r) * z) for r in range(3)]
            goals = [
                frac(2 * x - 2 * center)
                for x in (lo + margin, hi - margin, -lo - margin, -hi + margin)
            ]
            cuts = sorted({v / 2 for v in terms + goals})
            nxt = []
            for l, h, pos, neg in live:
                B = [l] + [r for r in cuts if l < r < h] + [h]
                for p, q in zip(B, B[1:]):
                    t = (p + q) / 2
                    step = vm(t + i * z) - 8 * t
                    F, G = (pos + step, neg) if sign > 0 else (pos, neg - step)
                    y = frac(2 * t + 2 * center) / 2
                    dy = 1
                    if y > field(".25"):
                        y = field(".5") - y
                        dy = -1
                    if lo + margin < y < hi - margin:
                        count += 1
                        A = 8 * j + rate * (dy - 1)
                        C = (F if sign > 0 else G) + rate * (y - dy * t) + margin
                        assert A != 0
                        root = -C / A
                        if A > 0:
                            p = max(p, root)
                        else:
                            q = min(q, root)
                        assert p != q
                    if p < q:
                        nxt.append((p, q, F, G))
            live = nxt
            if not live:
                print("initial", rate, j, count, flush=True)
                return
    print("FAIL", [(l.decimal(), h.decimal()) for l, h, *_ in live])
    assert False


if __name__ == "__main__":
    for rate in [0, 4]:
        initial(rate, 800)


def term(x):
    assert 0 < x < 1 and x != d and x != 2 * d
    return w - 4 * x + 2 * int(x > d) + int(x > 2 * d)


def induction(mid, bmult):
    A = 48 * tau
    B = bmult * tau
    upper = mid + tau * R
    cuts = set([field(0), 2 * d, d, field(1)])
    for i in range(179):
        x = frac(upper * 2 + i * z) / (2 * tau)
        if 0 <= x <= 1:
            cuts.add(x)
    for l, h in zip(sorted(cuts), sorted(cuts)[1:]):
        for x in [(l + 2 * h) / 3, (2 * l + h) / 3]:
            J = 77 if x < 2 * d else 89
            t = upper - x * tau
            y = frac(x + rho)
            assert 2 * (t + J * z - upper + tau * y) == (45 if J == 77 else 52)
            val = sum(vm(t + i * z) for i in range(J))
            assert val == term(x) + A * (y * y - x * x) + B * (y - x), (
                x,
                val,
                term(x) + A * (y * y - x * x) + B * (y - x),
            )
    print("induce", mid.decimal(), bmult, len(cuts) - 1, flush=True)


def initial_return(rate):
    A = 48 * tau
    B = (120 - rate) * tau
    eps = field(".002")
    rad = field(".03")
    live = [
        (l, h, field(0), field(0)) for l, h in [(R - rad, R - eps), (R + eps, R + rad)]
    ]
    count = 0
    for g in range(1, 161):
        for sign in (1, -1):
            j = sign * g
            i = g - 1 if sign > 0 else -g
            cuts = sorted(
                {frac(y - i * rho) for y in (field(0), d, 2 * d)} | {frac(-j * rho)}
            )
            nxt = []
            for l, h, pos, neg in live:
                U = [l] + [u for u in cuts if l < u < h] + [h]
                for p, q in zip(U, U[1:]):
                    x = (p + q) / 2
                    step = term(frac(x + i * rho)) + 4 * x
                    F, G = (pos + step, neg) if sign > 0 else (pos, neg - step)
                    y = frac(x + j * rho)
                    D = y - x
                    slope = -4 * j + 2 * A * D
                    C = (F if sign > 0 else G) + D * (A * D + B) + margin
                    assert slope != 0
                    root = -C / slope
                    if slope > 0:
                        p = max(p, root)
                    else:
                        q = min(q, root)
                    count += 1
                    assert p != q
                    if p < q:
                        nxt.append((p, q, F, G))
            live = nxt
            if not live:
                print("return", rate, j, count, flush=True)
                break
        if not live:
            break
    assert not live
    aa = 4 * w + A * w * w
    bb = 10 * w + w * (B + 2 * A * R * (1 - w))
    v = (3 + s) / 6 - bb
    assert field(".288") < aa < field(".289") and field(".650") < bb < field(".789")
    assert 0 < v < field(".138") and 0 < aa - s / 6 < v / 100
    print("after inducing", aa.decimal(), bb.decimal())


if __name__ == "__main__":
    induction(c, 120)
    induction(a, 132)
    for rate in (0, 4):
        initial_return(rate)
