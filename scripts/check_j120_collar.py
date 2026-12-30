"""An interior degree or a large empty disk from a thin boundary collar.

See J120-collar-zh.md. The core module proposes LP multipliers in
default mode and checks them with integers. Use --save FILE to
write a gzip replay, and --replay FILE to verify it without SciPy.
"""

import argparse
from contextlib import ExitStack
import gzip
import json
from pathlib import Path

import numpy as np

import check_j120_nets as core
from fractions import Fraction as F
from check_j120_outward import trig
from check_j120_nets import (
    U,
    S,
    sine,
    Program,
    Net,
    Panel,
    word,
    disk,
    contour,
    hints,
    key,
    reverse,
)


def math_checks():
    core.constants()
    # The 7-fan comparison uses g=50.75 degrees and u > 105-g.
    g = F(203, 4)
    assert 4 * trig(g / 2)[0] * trig(105 - g, cosine=True)[0] > 1
    assert 2 * trig(g)[1] * 64566 < 100000
    assert 2 * trig(g)[0] * 64567 > 100000
    # Area >= sqrt(3)/4 * (1+.372 sum(l-1)) on [1,1.415]^3.
    for i in range(1, 4):
        a, b, c = [1415] * i + [1000] * (3 - i)
        p = a + b + c
        assert (
            p * (p - 2 * a) * (p - 2 * b) * (p - 2 * c)
            >= 3 * (1000000 + 372 * i * 415) ** 2
        )
    assert 1415**2 >= 2 * 1000**2
    # Taylor remainder for the sine quotient.
    assert 1415 * 2 * 31416**2 * 10**6 < 2000 * 8 * 18000000**2


def plane_data():
    # The least angle d ranges from 45 to 60 degrees. Split the
    # parameter triangle into 450^2 congruent small triangles.
    q = np.arange(451)
    i, j = np.nonzero(q[:, None] + q <= 450)
    z = np.stack([1350 + i, 1350 + i + 3 * j, 2700 - 2 * i - 3 * j], axis=1)
    assert z.min() == 1350 and z.max() == 2700 and np.all(z.sum(1) == 5400)
    sn = np.array([sine(t) for t in range(1350, 2701)], dtype=np.int64)
    assert np.all(sn > 7 * U // 10)
    A = sn[z - 1350]
    for den in [A[:, 0:1], sn[0]]:
        lengths = A * S // den - S
        angles = z * (S // 1800) - S
        for k in range(3):
            yield np.column_stack(
                [np.roll(lengths, -k, axis=1), np.roll(angles, -k, axis=1)[:, :2]]
            )


def planes():
    sets = json.loads(Path(__file__).with_name("j120_collar.json").read_text())
    rows = sum(sets, [])
    assert all(
        len(x) == 5 and all(type(y) == int and abs(y) <= 10000 for y in x) for x in rows
    )
    a = np.asarray(rows, dtype=np.int64)
    v = np.full(len(rows), -(10**15), dtype=np.int64)
    for x in plane_data():
        assert np.max(np.abs(x)) <= S
        for y in np.array_split(x, 10):
            v = np.maximum(v, (y @ a.T).max(0))
    assert v.min() > -(10**15)
    support = {tuple(r): int(b) + 14 * sum(map(abs, r[:3])) for r, b in zip(rows, v)}
    return [[(tuple(r), support[tuple(r)]) for r in R] for R in sets]


class Collar(Net):
    """The first ring has the small cap. All remaining faces allow 45 degrees."""

    def __init__(self, base, v, P, depth):
        pts, faces, kk, _, _, _ = disk(word(v))
        self.plane = P
        m = len(kk)
        active = set(range(m))
        for _ in range(depth - 1):
            active.update(
                {i for tri in faces if any(x in active for x in tri) for i in tri}
            )
        self.caps = [min(t) < m for t in faces if any(i in active for i in t)]
        self.count = 0
        self.costs = []
        super().__init__(base, v, depth)
        # The last row is the area inequality. The cost of an edge
        # depends on the incident face, even when two faces share it.
        n = len(self.costs)
        assert self.count == len(self.caps)
        assert self.rows[-1][:n] == tuple((j, 550) for j, c in self.costs)
        assert len(self.rows[-1]) == n + 2 * m and all(
            c == 934 for j, c in self.rows[-1][n:]
        )
        self.rows[-1] = tuple(self.costs) + self.rows[-1][n:]

    def edge(self):
        return self.var(0, 415 * S // 1000)

    def tri(self, i, j, k):
        small = self.caps[self.count]
        self.count += 1
        self.costs.extend((a, 550 if small else 372) for a in (i, j, k))
        if small:
            for a in (i, j, k):
                self.cut(a, 0, 176 * S // 1000)
            return super().tri(i, j, k)
        x, y, z = [self.var(-S // 4, S // 2) for _ in range(3)]
        self.eq([(x, 1), (y, 1), (z, 1)], 0)
        self.facets([i, j, k, x, y], self.plane)
        return x, y, z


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
    a[0, 180:282] = 0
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
    bound = int(max(np.max(b[0, 78:180]), np.max(b[1:, 180:270])))
    print("ten-step loss x 10^6", bound)
    assert 0 < bound <= 349145 < 356566


def joint(base, a, b):
    """A common one-face corner. The two copies of the triangle agree."""
    assert a[2] == b[0] == "e"
    z = Program(base)
    parts = []
    for i, s in enumerate((a, b)):
        p = Panel(base, *s, hints(*s))
        off = len(z.bounds)
        z.bounds.extend(p.bounds)
        for row, v in zip(p.rows, p.b):
            z.put([(off + k, c) for k, c in row], v)
        parts.append([[(off + k, c) for k, c in row] for row in p.corners[1 - i]])
    x, y = parts
    for i, j in [(0, 1), (1, 0), (2, 3), (3, 2), (4, 4)]:
        z.eq(x[i] + [(k, -c) for k, c in y[j]], 0)
    z.eq(x[5] + y[6], S // 2)
    return z


def graph(base):
    ports = {}
    for v in core.cases():
        h = hints(*v)
        if not h:
            continue
        p = Panel(base, *v, h)
        if not p.start():
            continue
        r = p.supports()
        ports[v] = r
        if reverse(v) != v:
            ports[reverse(v)] = r[::-1]
    paths, ok = core.pairs(ports)
    ids = {s: i for i, s in enumerate(paths)}
    focal = ("e", "342424243", "e")
    j = ids[focal]
    assert reverse(focal) == focal
    n = 0
    for i in np.flatnonzero(ok[:, j]):
        a = paths[i]
        if not "".join(a).endswith("43e"):
            continue
        if not joint(base, a, focal).start():
            ok[i, j] = False
            ok[j, ids[reverse(a)]] = False
            n += 1
    print("joint certificates", n, flush=True)

    # For each i,k find the lowest turn of an intermediary wall on i->k.
    # Only the Boolean question of existence uses matrix multiplication.
    t = np.array([key(s)[2] for s in paths], dtype=np.int64)
    assert len(t) < 2000 and np.max(abs(t)) < 40
    assert np.min(t[ok.any(0)]) >= 1 and np.max(t[ok.any(0)]) <= 4
    P = np.full(ok.shape, 1000, dtype=np.int64)
    for h in (4, 3, 2, 1):
        v = ok[:, t == h].astype(np.int16) @ ok[t == h, :]
        P[v > 0] = h
    total = P + P.T + t[:, None] + t[None, :]
    print("minimum four-wall turn", total.min(), flush=True)
    assert np.min(total) >= 6
    return list(core.cycles(paths, ok))


def ribbon(v):
    for i in range(4):
        w = word(v[i:] + v[:i])
        if list(map(len, w)) != [9, 11, 9, 11]:
            continue
        _, _, s, _, d = contour(w)
        a = [[(j - d[0]) % 6 for k, j in zip(s, d) if k == q] for q in range(4)]
        if (
            a[0] == [0] * 9
            and a[2] == [3] * 9
            and set(a[1]) <= {1, 2}
            and a[3] == [x + 3 for x in a[1][::-1]]
        ):
            return True
    return False


def ten_applies(v):
    def end(s, a):
        # A d or b end is already bounded. An e end next to 4 or 34
        # uses a bound on the other first step and the common triangle.
        return s in "bd" or (
            s == "e"
            and (a[1].startswith("4") or (a[0] == "e" and a[1].startswith("34")))
        )

    for i, (a, w, b) in enumerate(v):
        if w == "3" * 9 and end(a, reverse(v[i - 1])) and end(b, v[(i + 1) % 4]):
            return True
    return False


def work():
    math_checks()
    ten()
    base = core.make(Path(__file__).with_name("j120_nets.json"))
    pool = graph(base)
    print("flat codes", len(pool), flush=True)
    other = []
    r = c = 0
    for v in pool:
        # Require a simple development before using it to infer incidences.
        assert disk(word(v)) is not None
        if ribbon(v):
            r += 1
        elif ten_applies(v):
            c += 1
        else:
            other.append(v)
    print("row strips", r, "ten-step exclusions", c, "others", len(other), flush=True)
    for depth, p in zip([2, 8, 8, 8], planes(), strict=True):
        other = [v for v in other if Collar(base, v, p, depth).start()]
        print("layers", depth, "directions", len(p), "remain", len(other), flush=True)
    assert not other, other
    if core.SOURCE is not None:
        assert not core.SOURCE.read(1)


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
        work()


if __name__ == "__main__":
    main()
