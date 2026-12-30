"""Recover the standard 120-site mesh with small covering radius.

See papers/square/J120-nets-zh.md. Use Python 3, NumPy (matrix arithmetic
and pair filters) and SciPy 1.17.0 (LP proposals). --save FILE creates a
gzip stream of dual proposals. --replay FILE needs NumPy but not SciPy.
All eliminations use integer arithmetic.
"""

import argparse
from collections import Counter, defaultdict
from contextlib import ExitStack
from fractions import Fraction as F
from functools import lru_cache
import gzip
from itertools import product
import json
from math import factorial
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Assertions are needed.")

SOURCE = None
DEST = None


def constants():
    # Compare the three non-equilateral endpoint cases for the area cost.
    for i in range(1, 4):
        a, b, c = [1176] * i + [1000] * (3 - i)
        p = a + b + c
        assert (
            100**2 * p * (p - 2 * a) * (p - 2 * b) * (p - 2 * c)
            >= 3 * 10**6 * (100000 + 55 * i * 176) ** 2
        )
    assert 934**2 * 3 * 618034**2 < 10**18
    assert 5 * 10**12 < (2 * 618034 + 10**6) ** 2
    assert (4 * 9643434**2) ** 2 < 3 * (214765 * 10**9) ** 2
    # Interpolation errors for a grid with spacing pi/1800.
    h = F(31416, 18000000)
    assert F(1237, 1000) * 4 * h**2 / 8 < F(2, 10**6)
    assert (F(1571, 1000) ** 23 / factorial(23)) < F(1, 10**13)


S = 6000000
D = S // 600
U = 10**11


@lru_cache(None)
def sine(i):
    # angle i/30 degrees
    assert 0 <= i <= 2700
    x = F(3141592653589793 * i, 5400 * 10**15)
    v = sum((-1) ** j * x ** (2 * j + 1) / factorial(2 * j + 1) for j in range(11))
    return v * U // 1


def triangles():
    for i in range(181):
        for j in range(181 - i):
            z = [1620 + i, 1620 + i + 3 * j, 2160 - 2 * i - 3 * j]
            for k in (1620 + i, 1620):
                l = [sine(v) * S // sine(k) - S for v in z]
                for n in range(3):
                    a, b = z[n], z[(n + 1) % 3]
                    yield l[n:] + l[:n] + [a * S // 1800 - S, b * S // 1800 - S]


def steps(l=-360, h=360):
    u = sine(1620)
    for p in range(180, 361):
        w = S * sine(2700 - 3 * p) // u - S
        for q in range(max(-p, l), min(p, h) + 1):
            y = S * sine(2700 - 3 * p) * sine(2700 - 3 * abs(q)) // (u * U) - S
            a = S * sine(3 * (p - q)) // (2 * u)
            b = S * sine(3 * (p + q)) // (2 * u)
            yield [w, q * D, y, a, b]
            r = S * sine(2700 - 3 * p) * sine(3 * abs(q)) // (u * U)
            yield [w, q * D, y, r if q < 0 else 0, r if q > 0 else 0]


def make(name):
    a, b = json.loads(Path(name).read_text())
    # All endpoint entries and normals are small enough for int64.
    assert len(a) and all(
        len(z) == 5 and all(type(x) == int and abs(x) <= 1000 for x in z) for z in a
    )
    pts = np.array(list(triangles()), dtype=np.int64)
    assert np.max(abs(pts)) <= S
    m = (pts @ np.asarray(a, dtype=np.int64).T).max(axis=0)
    p = [(tuple(z), int(y) + 14 * sum(map(abs, z[:3]))) for z, y in zip(a, m)]
    pts = np.array(list(steps()), dtype=np.int64)
    assert np.max(abs(pts)) <= S
    b += [[0, q, 0, 1000, -1000] for q in (890, 1000, 1047, 1100)]
    b += [[0, -q, 0, -1000, 1000] for q in (890, 1000, 1047, 1100)]
    assert all(
        len(v) == 5 and all(type(x) == int and abs(x) <= 1100 for x in v) for v in b
    )
    w = pts @ np.asarray(b, dtype=np.int64).T
    mat = np.full((721, len(b)), -(10**15), dtype=np.int64)
    np.maximum.at(mat, pts[:, 1] // D + 360, w)

    assert np.min(mat) > -(10**15)

    @lru_cache(None)
    def q(lo, hi):
        assert -360 <= lo <= hi <= 360
        v = mat[lo + 360 : hi + 361].max(axis=0)
        return [
            (tuple(r), int(z) + 14 * (abs(r[0]) + sum(map(abs, r[2:]))))
            for r, z in zip(b, v)
        ]

    return p, q


class Program:
    def __init__(self, base):
        self.P, self.Q = base
        self.bounds = []
        self.rows = []
        self.b = []

    def var(self, lo=0, hi=619 * S // 1000):
        i = len(self.bounds)
        self.bounds.append((lo, hi))
        return i

    def cut(self, i, lo, hi):
        a, b = self.bounds[i]
        self.bounds[i] = (max(lo, a), min(hi, b))

    def fixed(self, i, r=0):
        self.cut(i, r, r)

    def put(self, v, b):
        self.rows.append(tuple(v))
        self.b.append(b)

    def eq(self, v, b):
        self.put(v, b)
        self.put([(i, -a) for i, a in v], -b)

    def facets(self, cols, base):
        for a, b in base:
            self.put(zip(cols, a), b)

    def edge(self):
        return self.var(0, 176 * S // 1000)

    def tri(self, i, j, k):
        x, y, z = a = [self.var(-S // 10, S // 5) for _ in range(3)]
        self.eq([(x, 1), (y, 1), (z, 1)], 0)
        self.facets([i, j, k, x, y], self.P)
        return a

    def upper(self, objective, dual, den):
        # Integer upper bound on a linear functional over the LP
        coeff = [0] * len(self.bounds)
        for i, v in objective:
            coeff[i] += v * den
        r = 0
        for j, q in dual:
            assert type(q) == type(j) == int and 0 <= q and 0 <= j < len(self.b)
            r += q * self.b[j]
            for i, v in self.rows[j]:
                coeff[i] -= q * v
        for k, (a, b) in zip(coeff, self.bounds):
            r += k * (a if k < 0 else b)
        return -(-r // den)

    def start(self):
        # Only a contradictory box or a strict dual proof can return False.
        # In proposal mode we first minimize a common nonnegative slack.
        if any(a > b for a, b in self.bounds):
            return False
        if SOURCE is not None:
            return self.evidence([]) >= 0
        from scipy.optimize._highspy._core import _Highs
        from scipy.sparse import csr_matrix

        n = len(self.bounds)
        m = len(self.rows)
        scales = [max(abs(x) for j, x in row) for row in self.rows]
        M = csr_matrix(
            (
                [v / sc for row, sc in zip(self.rows, scales) for _, v in row],
                [i for row in self.rows for i, v in row],
                np.cumsum([0] + list(map(len, self.rows))),
            ),
            shape=(m, n),
        )
        M.sum_duplicates()
        h = _Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.setOptionValue("simplex_strategy", 1 if len(self.b) > 2300 else 4)
        h.setOptionValue("simplex_iteration_limit", 10000)
        h.setOptionValue("presolve", "off")
        h.addVars(n, *(np.array(self.bounds, dtype=float).T / S))
        h.addRows(
            m,
            np.full(m, -np.inf),
            np.array(self.b) / scales / S,
            M.nnz,
            M.indptr,
            M.indices,
            M.data,
        )
        h.addCol(1.0, 0.0, 100.0, m, np.arange(m), -np.ones(m))
        self.engine = h
        self.scale = np.array(scales, dtype=float)
        self.obj = []
        h.run()
        if self.evidence([]) < 0:
            return False
        h.changeColBounds(n, 0.0, 0.0)
        h.changeColCost(n, 0.0)
        return True

    def evidence(self, c):
        den = 10**11
        if SOURCE is not None:
            return self.upper(c, json.loads(next(SOURCE)), den)
        q = np.asarray(self.engine.getSolution().row_dual)
        a = np.rint(np.maximum(0.0, -den * q / self.scale))
        d = [(int(i), int(a[i])) for i in np.flatnonzero(a)]
        if DEST is not None:
            print(json.dumps(d, separators=(",", ":")), file=DEST)
        return self.upper(c, d, den)

    def optimize(self, c):
        if SOURCE is not None:
            return self.evidence(c)
        h = self.engine
        for j, x in self.obj:
            h.changeColCost(j, 0.0)
        self.obj = c
        assert len(c) == len(set(j for j, x in c))
        for j, x in c:
            h.changeColCost(j, -float(x))
        h.run()
        return self.evidence(c)

    def span(self, c):
        return -self.optimize([(j, -x) for j, x in c]), self.optimize(c)


def walls(n):
    for s in product("234", repeat=n - 1):
        w = "".join(s)
        if any(x in w for x in ("22", "44", "343", "434")):
            continue
        yield w


def ports(s):
    # labels: a=turn1 D2, b=turn1 Z3, c=turn2 D2, d=turn2 D3, e=turn2 Z3, f=turn2 Z4
    return {"2": "ac", "3": "bde", "4": "f"}[s[0]]


def options(w):
    for a, b in product(ports(w), ports(w[::-1])):
        if (a, w, b) <= (b, w[::-1], a):
            yield a, w, b


def hints(a, w, b):
    n = len(w) + 1
    h = ("#" if a in "acd" else "0") + w + ("#" if b in "acd" else "0")
    # A hash marks a positive endpoint depth. A zero marks the wall.
    lo = [-360] * n
    hi = [360] * n
    zero = {i for i, v in enumerate(h) if v in "02"}
    pos = {i for i, v in enumerate(h) if v in "#4"}
    unit = set()
    for i in range(1, n):
        if h[i] == "3" and (h[i - 1] in "24" or h[i + 1] in "24"):
            pos.add(i)
            unit.update((i - 1, i))
    for v, t in ((a, 1), (b, -1)):

        def idx(i):
            return i if t > 0 else n - 1 - i

        def bound(i, x, y):
            j = idx(i)
            if t < 0:
                x, y = -y, -x
            lo[j] = max(lo[j], x)
            hi[j] = min(hi[j], y)

        if v in "acd":
            unit.add(idx(0))
        bound(
            0,
            *{
                "a": (-360, -180),
                "b": (0, 180),
                "c": (-180, 0),
                "d": (-180, 0),
                "e": (0, 360),
                "f": (180, 360),
            }[v]
        )
        z = h[::t]
        for i in range(1, n):
            if z[i : i + 2] == "43":
                bound(i - 1, 220, 290)
                bound(i, -137, -96)
                bound(i + 1, -163, -96)
                unit.add(idx(i - 1))
                for j in (i - 1, i + 2):
                    zero.add(j if t > 0 else n - j)
            if z[i] == "4":
                if z[i - 1] != "3" and z[i + 1] != "3":
                    bound(i - 1, 180, 360)
                    bound(i, -360, -180)
                bound(i - 1, 0, 360)
                bound(i, -360, 0)
    if zero & pos:
        return None
    for i in zero:
        if i > 0:
            hi[i - 1] = min(hi[i - 1], 0)
        if i < n:
            lo[i] = max(lo[i], 0)
    for j in range(40):
        old = (lo[:], hi[:], len(unit))
        for i in range(1, n):
            u, v = {
                "2": (360, 720),
                "3": (-360, 0 if i in pos else 180),
                "4": (-1080, -360),
            }[h[i]]
            lo[i] = max(lo[i], lo[i - 1] + u)
            hi[i] = min(hi[i], hi[i - 1] + v)
            lo[i - 1] = max(lo[i - 1], lo[i] - v)
            hi[i - 1] = min(hi[i - 1], hi[i] - u)
            if h[i] == "4" and hi[i - 1] - lo[i] <= 540:
                unit.update((i - 1, i))
            if i - 1 in zero and i + 1 in zero and i - 1 in unit and i in unit:
                lo[i - 1] = max(lo[i - 1], -hi[i])
                hi[i - 1] = min(hi[i - 1], -lo[i])
                lo[i] = max(lo[i], -hi[i - 1])
                hi[i] = min(hi[i], -lo[i - 1])
        if any(x > y or x >= 360 or y <= -360 for x, y in zip(lo, hi)):
            return None
        if old == (lo, hi, len(unit)):
            break
    return lo, hi, zero, pos, unit


def impose(a, hint, flag, w, last, h, x, t, y, e):
    lo, hi, zero, pos, unit = hint
    for i in zero:
        a.fixed(h[i])
    for i in unit:
        a.fixed(x[i])
    for j, s in enumerate((flag, last)):
        if s in "acd":
            a.fixed(e[j])
    for i, s in enumerate(w, 1):
        if s == "3" and i in pos:
            a.put([(t[i], 1), (t[i - 1], -1)], 0)
        if i - 1 in zero and i + 1 in zero and i - 1 in unit and i in unit:
            a.eq([(t[i], 1), (t[i - 1], 1)], 0)
        if s == "4" and i - 1 in zero and i + 1 in zero:
            a.cut(h[i], 309 * S // 1000, S)
    for i, (l, u) in enumerate(zip(lo, hi)):
        a.cut(t[i], l * D, u * D)
        a.facets([x[i], t[i], y[i], h[i], h[i + 1]], a.Q(l, u))


class Panel(Program):
    """One wall. The other two lengths in each step triangle are
    start and stop (joining the third site to the two endpoints).
    """

    def __init__(self, base, f, w, g, hint):
        super().__init__(base)
        m = len(w) + 1
        h = [self.var() for _ in range(m + 1)]
        e = [self.var(), self.var()]
        x = [self.edge() for _ in range(m)]
        t = [self.var(-360 * D, 360 * D) for _ in range(m)]
        y = [self.var(-191 * S // 1000, 176 * S // 1000) for _ in range(m)]
        start = [self.edge() for _ in range(m)]
        stop = [self.edge() for _ in range(m)]
        p = [self.tri(v, u, l) for u, v, l in zip(start, stop, x)]
        self.corners = []
        for i, s in enumerate(w, 1):
            ang = [p[i - 1][1], p[i][0]]
            a, b = stop[i - 1], start[i]
            if s == "2":
                self.eq([(a, 1), (b, -1)], 0)
            else:
                if s == "4":
                    c = self.edge()
                    ang.append(self.tri(self.edge(), a, c)[0])
                    a = c
                ang.append(self.tri(self.edge(), a, b)[0])
            self.eq(
                [(j, 1) for j in ang] + [(t[i], 1), (t[i - 1], -1)], (3 - int(s)) * S
            )
        for j, (d, z, q, k, v, u, r) in enumerate(
            (
                (h[0], x[0], t[0], 1, start[0], p[0][0], f),
                (h[m], x[-1], t[-1], -1, stop[-1], p[-1][1], g),
            )
        ):
            fields = [
                [(d, 1)],
                [(e[j], 1)],
                [(z, 1)],
                [(v, 1)],
                [(u, 1)],
                [(q, k)],
                [(q, k), (u, 1)],
            ]
            if r in "ab":
                self.put([(q, k), (u, 1)], S // 5)
                self.put([(q, -k), (u, -1)], S)
            self.corners.append(fields)
        self.spanL = [(j, 1) for j in y + e]
        self.put(self.spanL, 9643434 * 6 - m * S)
        self.put([(j, -v) for j, v in self.spanL], m * S - 9490000 * 6)
        impose(self, hint, f, w, g, h, x, t, y, e)

    def supports(self):
        return [[self.span(c) for c in v] for v in self.corners]


def cases():
    for m in range(8, 12):
        for w in walls(m):
            for a, w, b in options(w):
                yield a, w, b


DIG = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def rotate(x, y, a):
    u, v = DIG[a % 6]
    p, q = DIG[(a + 1) % 6]
    return x * u + y * p, x * v + y * q


def key(s):
    f, w, g = s
    x = y = k = t = 0
    for u in [1 if f in "ab" else 2] + [3 - int(v) for v in w]:
        k += u
        a, b = DIG[k % 6]
        t += 1 + x * b - y * a
        x += a
        y += b
    return x, y, k, t


def join(v, w):
    x, y, k, t = v
    a, b, h, u = w
    a, b = rotate(a, b, k)
    return x + a, y + b, k + h, t + u + x * b - y * a


def target(v):
    x, y, k, t = v
    a, b = rotate(-x, -y, -k)
    return a, b, 6 - k, 238 - t


def reverse(s):
    f, w, g = s
    return g, w[::-1], f


def pairs(A):
    paths = sorted(A)
    v = np.asarray([A[x] for x in paths], dtype=np.int64)
    assert np.max(abs(v)) < 10**12
    n = len(v)
    start = np.array([x[0] for x in paths])
    stop = np.array([x[2] for x in paths])
    z = v[:, 0]
    ok = np.zeros((n, n), dtype=bool)
    links = set("ab ba ce ec cf fc de ed df fd ee ef fe".split())
    for i, b in enumerate(stop):
        h = v[i, 1]

        def eq(j, k):
            return (h[j, 0] <= z[:, k, 1]) & (z[:, k, 0] <= h[j, 1])

        def add(j, k, c):
            return (h[j, 0] + z[:, k, 0] <= c) & (c <= h[j, 1] + z[:, k, 1])

        r = np.isin(start, [x[1] for x in links if x[0] == b])
        r &= eq(0, 1) & eq(1, 0)
        if b in "ab":
            r &= eq(3, 3) & add(6, 6, -S // 2)
        else:
            r &= eq(2, 3) & eq(3, 2) & eq(4, 4) & add(5, 6, S // 2) & add(6, 5, S // 2)
        ok[i] = r
    print("panels", n, "pairs", ok.sum(), flush=True)
    while True:
        sel = ok.any(0) & ok.any(1)
        a = ok & sel[:, None] & sel[None, :]
        if a.sum() == ok.sum():
            break
        ok = a
    print("after", sel.sum(), ok.sum(), flush=True)
    return paths, ok


def cycles(paths, ok):
    n = len(paths)
    q = [key(x) for x in paths]
    t = [x[0] in "ab" for x in paths]
    b = [s[2] in "ab" for s in paths]
    ids = {s: i for i, s in enumerate(paths)}
    rev = [ids[reverse(s)] for s in paths]
    pairs = defaultdict(list)
    for i in range(n):
        for j in map(int, np.flatnonzero(ok[i])):
            pairs[join(q[i], q[j]), t[i], b[j]].append((i, j))
    print("keys", len(pairs), flush=True)
    for (a, start, stop), v in pairs.items():
        other = pairs.get((target(a), stop, start))
        if not other:
            continue
        for i, j in v:
            if i > min(j, rev[i], rev[j]):
                continue
            for k, l in other:
                if i > min(k, l, rev[k], rev[l]) or not ok[j, k] or not ok[l, i]:
                    continue
                c = i, j, k, l
                d = rev[l], rev[k], rev[j], rev[i]
                if any(x[r:] + x[:r] < c for x in (c, d) for r in range(4)):
                    continue
                yield tuple(paths[u] for u in c)


def word(v):
    return tuple(("1" if a in "ab" else "2") + w for a, w, b in v)


def contour(word):
    d = x = y = 0
    w = []
    kk = []
    side = []
    slist = []
    path = []
    for j, s in enumerate(word):
        for i, c in enumerate(s):
            a = int(c) if i == 0 else 3 - int(c)
            kk.append(3 - a)
            d += a
            u, v = DIG[d % 6]
            w.append((x, y))
            x += u
            y += v
            side.append(j)
            slist.append(i)
            path.append(d)
    assert (x, y, d) == (0, 0, 6)
    return w, kk, side, slist, path


def disk(word):
    # flood from each oriented edge
    w, kk, side, slist, path = contour(word)
    if len(set(w)) != len(w):
        return None
    pts = list(w)
    pid = {x: i for i, x in enumerate(w)}
    abound = [(i, (i + 1) % len(w)) for i in range(len(w))]
    stack = abound.copy()
    seen = set(stack)
    a = set(stack)
    t = []
    while stack:
        i, j = stack.pop()
        if (i, j) not in a:
            continue
        a.remove((i, j))
        x, y = pts[i]
        u, v = pts[j]
        p = x - (v - y), y + (v - y) + (u - x)
        if p not in pid:
            pid[p] = len(pts)
            pts.append(p)
        h = pid[p]
        t.append([i, j, h])
        for e in [(i, h), (h, j)]:
            if e[::-1] in a:
                a.remove(e[::-1])
            elif e in seen:
                return None
            else:
                a.add(e)
                seen.add(e)
                stack.append(e)
        if len(t) > 240:
            return None
    if len(t) + len(w) != 238 or len(pts) != 120:
        return None
    rot = np.bincount(np.ravel(t))
    if np.any(rot[: len(w)] != np.array(kk)) or np.any(rot[len(w) :] != 6):
        return None
    return pts, t, kk, side, slist, path


class Net(Program):
    """Shared lengths, angle sums, corner offsets and total area cost."""

    def __init__(self, base, v, depth):
        super().__init__(base)
        w = word(v)
        p, faces, kk, side, ii, path = disk(w)
        at = {}

        def edge(i, j):
            s = min(i, j), max(i, j)
            if s not in at:
                at[s] = self.edge()
            return at[s]

        m = len(kk)
        t = [self.var(-360 * D, 360 * D) for _ in range(m)]
        x = [edge(i, (i + 1) % m) for i in range(m)]
        y = [self.var(-191 * S // 1000, 176 * S // 1000) for _ in range(m)]
        h = [self.var() for _ in range(m)]
        end = [
            h[(i + 1) % m] if side[i] == side[(i + 1) % m] else self.var()
            for i in range(m)
        ]
        a = [[] for i in range(120)]
        use = set(range(m))
        for _ in range(depth - 1):
            use.update({v for T in faces if any(i in use for i in T) for v in T})
        area = []
        for i, j, k in faces:
            if not (i in use or j in use or k in use):
                continue
            u, r, s = edge(j, k), edge(i, k), edge(i, j)
            area.extend([(u, 550), (r, 550), (s, 550)])
            alpha, beta, gamma = self.tri(u, r, s)
            a[i].append(alpha)
            a[j].append(beta)
            a[k].append(gamma)
        for i, T in enumerate(a):
            if i not in use:
                continue
            b = [(j, 1) for j in T]
            if i >= m:
                assert len(T) == 6
                self.eq(b, 0)
                continue
            assert len(T) == kk[i]
            b.extend([(t[i], 1), (t[i - 1], -1)])
            self.eq(b, (3 - kk[i]) * S - (3 * S // 2 if ii[i] == 0 else 0))
        L = self.var(6 * 9490000, 6 * 9643434)
        i = 0
        for flag, u, last in v:
            j = i + len(u) + 1
            endpoints = [end[i - 1], h[j % m]]
            self.eq([(q, 1) for q in y[i:j] + endpoints] + [(L, -1)], (i - j) * S)
            impose(
                self,
                hints(flag, u, last),
                flag,
                u,
                last,
                h[i:j] + [end[j - 1]],
                x[i:j],
                t[i:j],
                y[i:j],
                endpoints,
            )
            i = j
        for u in h + end:
            area.append((u, 934))
        self.put(area, (1000 * m - 23235) * S)
        if depth == 8:
            assert len(use) == 120 and len(at) == 357 - m


def work():
    constants()
    base = make(Path(__file__).with_name("j120_nets.json"))
    ports = {}
    c = Counter()
    for f, w, g in cases():
        v = f, w, g
        h = hints(*v)
        if not h:
            c["empty"] += 1
            continue
        a = Panel(base, *v, h)
        if not a.start():
            c["excluded"] += 1
            continue
        b = a.supports()
        ports[v] = b
        if reverse(v) != v:
            ports[reverse(v)] = b[::-1]
        c["retained"] += 1
    print("sides up to reversal", c, flush=True)
    pool = list(cycles(*pairs(ports)))
    print(
        "four-wall codes",
        len(pool),
        Counter(sum(map(len, word(v))) for v in pool),
        flush=True,
    )
    for depth in (2, 8):
        pool = [v for v in pool if Net(base, v, depth).start()]
        print("layers", depth, "retain", len(pool), flush=True)
    assert pool
    for v in pool:
        print(" ".join("".join(x) for x in v), flush=True)
        assert word(v) == ("12424242424", "233333333") * 2
    if SOURCE is not None:
        assert not SOURCE.read(1)


def main():
    global SOURCE, DEST
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--save")
    g.add_argument("--replay")
    a = p.parse_args()
    with ExitStack() as stack:
        if a.replay:
            SOURCE = stack.enter_context(gzip.open(a.replay, "rt"))
        if a.save:
            DEST = stack.enter_context(gzip.open(a.save, "xt", compresslevel=2))
        work()


if __name__ == "__main__":
    main()
