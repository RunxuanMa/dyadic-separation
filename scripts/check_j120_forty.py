"""A sharp count of 40 wall transitions in a dense square.

See J120-forty-zh.md. Run beside check_j120_nets.py and j120_nets.json.
Only uses SciPy to find multipliers. --save FILE writes a transcript,
--replay FILE uses NumPy and integer arithmetic to check it.
"""

import argparse
import gzip
from contextlib import ExitStack
from pathlib import Path

import numpy as np
import check_j120_nets as core
from check_j120_nets import U, S, D, sine, Panel, hints, cases

P = 10**6


def cosine(i):
    return sine(2700 - 3 * i) - 2


def f(i):
    return P * max(0, sine(3 * i) - 2) * cosine(i) // (U * (sine(1800) + 2))


def signcut(h, w):
    lo, hi, _, _, _ = h
    rr = "".join(w)
    for i in range(len(rr) - 1):
        if rr[i] == "3":
            hi[i] = min(hi[i], 180)
            lo[i] = max(lo[i], -270)
        if rr[i + 1] == "3":
            lo[i] = max(lo[i], -180)
            hi[i] = min(hi[i], 270)
    return all(x <= y for x, y in zip(lo, hi))


class Wall(Panel):
    def __init__(self, base, w, hint):
        self.m = m = len(w[1]) + 1
        self.w = w
        self.costs = []
        super().__init__(base, *w, hint)
        self.put(self.spanL, 9519696 * 6 - m * S)
        for j, x in enumerate((w[0], w[2])):
            offset = m + 1 + j
            if x == "b":
                self.cut(offset, 309 * S // 1000, 588 * S // 1000)
            if x in "ef":
                self.cut(offset, 0, 519 * S // 1000)
        self.zz = []
        for i, (l, u) in enumerate(zip(*hint[:2])):
            j, k = i, i + 1
            if u <= 0:
                j, k = k, j
                l, u = -u, -l
            t = i + 2 * m + 3
            x = t - m
            y = t + m
            sgn = k - j
            z = self.var(0, S)
            self.zz.append(z)
            mixed = l < 0
            if mixed:
                v = max(u, -l)
                tt = self.var(0, D * v)
                for r in [1, -1]:
                    self.put([(t, r), (tt, -1)], 0)
                self.put([(tt, u - l), (t, -(u + l))], -2 * l * u * D)
                t = tt
                l = 0
                u = v
            c = P * cosine(u) // (sine(1800) + 2)
            self.put([(z, -P), (j, c), (k, c)], 0)
            for p in [0, 3, 5, 10]:

                def value(d):
                    return f(d) - p * P + P * p * cosine(d) // U

                b = 0 if l == u else (value(u) - value(l))
                r = max(1, u - l)
                a = r * value(l) - l * b
                v = [
                    (z, -r * P),
                    (t, 600 * sgn * b),
                    (y, -r * p * P),
                    (x, r * (P * p * cosine(u) // U + 2 * f(l))),
                ]
                if not mixed:
                    v.append((j, 2 * r * c))
                self.put(v, -S * a)

    def tri(self, i, j, k):
        g = super().tri(i, j, k)
        d = self.var(0, S // 2)
        self.put([(d, -100), (i, 55), (j, 55), (k, 55)], 0)
        for x in g:
            self.put([(d, -1000), (x, 490)], 0)
            self.put([(d, -1000), (x, -981)], 0)
        self.costs.append(d)
        return g

    def lower(self):
        m = self.m
        pay = [(j, -2) for j in self.zz]
        for i, j in enumerate(self.costs):
            half = (
                i in (0, m)
                and self.w[0] in "def"
                or i in (m - 1, len(self.costs) - 1)
                and self.w[2] in "def"
            )
            pay.append((j, -1 if half else -2))
        return -self.optimize(pay)


def target(w):
    if len(w[1]) == 9:
        return 3000 if "b" in w else 2195
    return 5200 if "a" in w else 5720


def run(base):
    minima = {}
    cnt = feas = 0
    for w in cases():
        if "c" in w or len(w[1]) < 9 or w[1] == "3" * 9:
            continue
        h = hints(*w)
        if h is None or not signcut(h, w):
            continue
        p = Wall(base, w, h)
        cnt += 1
        if not p.start():
            continue
        feas += 1
        cost = p.lower()
        k = target(w)
        assert cost * 1000 > 2 * k * S, (w, cost, k)
        minima[k] = min(minima.get(k, 10**15), cost)
    print(cnt, feas, sorted(minima.items()), flush=True)
    assert 3 * 2195 + 5720 > 12289 and 2 * 2195 + 3000 + 5200 > 12289
    assert 2 * 5200 + 2195 > 12289
    assert (4 * 9519696**2) ** 2 < 3 * (209289 * 10**9) ** 2
    if core.SOURCE is not None:
        assert not core.SOURCE.read(1)


def ten():
    assert (727**2 + 1000**2) * 10**6 > (2 * 618034) ** 2
    # use t -> [t/5,(t+1)/5], row index t+180
    slopes = range(-180, 180)
    tables = []

    def sin(t):
        return sine(6 * abs(t)) * (1 if t >= 0 else -1)

    def cos(t):
        return sine(2700 - 6 * abs(t))

    for t in slopes:
        lower = (1000 * (sin(t) - 2)) // U - 1
        upper = -((-1000 * (sin(t + 1) + 2)) // U) + 1
        cost = 10**6 - (10**6 * (min(cos(t), cos(t + 1)) - 2)) // U
        cap = (727 * (max(cos(t), cos(t + 1)) + 2)) // U + 2
        assert 0 <= cost < 200000
        tables.append((lower, upper, cost, cap))
    low = -(10**8)
    a = np.full((620, 360), low, dtype=np.int64)
    # First vertex either lies on the wall, or has a negative first tilt.
    a[0, 180:] = 0
    a[1:, 90:180] = 0
    for i in range(10):
        b = np.full_like(a, low)
        for j, (d, e, c, w) in enumerate(tables):
            for q in range(d, e + 1):
                if (j >= 180 and q < 0) or (j < 180 and q > 0):
                    continue
                lo, hi = max(0, -q), min(620, 620 - q, (w - q) // 2 + 1)
                if lo >= hi:
                    continue
                v = b[lo + q : hi + q, j]
                np.maximum(v, a[lo:hi, j] + c, out=v)
        if i == 9:
            break
        # Only a zero-depth vertex can increase the angle between steps.
        a.fill(low)
        for j in range(360):
            if 180 <= j <= 270:
                a[0, j] = np.max(b[0, max(0, j - 91) : 181])
            a[1:, j] = np.max(b[1:, max(0, j - 1) : j + 182], axis=1)
    bound = int(max(np.max(b[0, :180]), np.max(b[1:, 180:270])))
    print("ten-step loss x 10^6", bound)
    assert 0 < bound < 480304


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--save")
    g.add_argument("--replay")
    a = p.parse_args()
    with ExitStack() as stack:
        if a.replay:
            core.SOURCE = stack.enter_context(gzip.open(a.replay, "rt"))
        if a.save:
            core.DEST = stack.enter_context(gzip.open(a.save, "xt", compresslevel=2))
        core.constants()
        ten()
        run(core.make(Path(__file__).with_name("j120_nets.json")))


if __name__ == "__main__":
    main()
