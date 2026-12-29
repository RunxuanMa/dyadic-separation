"""Replay J120-passages-zh.md with the Python standard library."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import isqrt
from pathlib import Path

from check_j120_kernels import Q, Potential, cover, trial
from check_j120_paths import counts


DEP = (0, 200, 400, 500, 600, 700, 732, 800, 866, 1000, 1100, 1200,
       1350, 1500, 1732, 2000, 2250, 2500)
B = 12 * 10**7
LEVELS = tuple((d+r)*B//1000 for r in (0, 1000) for d in DEP)
D = len(DEP)
K = 4


def ceiling(a, b):
    return -((-a)//b)


def reach(s):
    return min(B, isqrt(B*B-s*s)+1)


def rho(y):
    if y >= B:
        return 0
    return max(0, (isqrt(3*(B*B-y*y))-y)//2)


def starts():
    # Number of minimum vertices used, minimum height, then two
    # pairs (first rise, subsequent rise), all lower bounds.
    wall = []
    for i in range(7):
        v = i*B//12
        wall.append((v, max(B//2, rho(v+B//12))))
    for z, a, b in product((1, 2), wall, wall):
        yield True, (z, 0, a, b)
    for d, e in zip(DEP, DEP[1:]):
        if d >= 866:
            break
        y, h = d*B//1000, e*B//1000
        s = (isqrt(B*B-h*h//3)-h)//2
        assert h*h % 3 == 0 and 0 < s < B
        v = rho(h)
        # Positive height in [y,h]. The strong arm is taken on the left.
        yield False, (1, y, (v, v), (0, max(s, rho(h+s//2))))
        yield False, (1, y, (v, v), (s//2, s))


@lru_cache(None)
def arm(j, cell, y, steps):
    # Outward coordinate increases to the right. The starting vertex
    # lies in the open cell (cell, cell+1)/K relative to the common center.
    f, g = steps
    b, c = reach(f), reach(g)
    far = (j*K//2-cell-1)*B//K
    near = far-j*B
    if far <= 0:
        return (0,)*len(LEVELS)
    assert g > 0 and 0 < c <= b <= B
    if near < 0:
        skip = 0
        n = max(0, 1+(far-b)//c)
    else:
        skip = max(0, 1+(near-b)//c)
        n = 1+(j*B-(c if skip else b))//c
    return tuple(max(0, n-max(0, ceiling(t-y-f, g)-skip)) for t in LEVELS)


def loss(wall, high, e):
    if wall:
        for threshold, number in ((866, 4), (1500, 6), (2000, 8), (2500, 10)):
            if e <= threshold*B//1000:
                return number
    if e <= 866*B//1000:
        return 0 if high else 2
    if e <= 1200*B//1000:
        return 7
    if e <= 1732*B//1000:
        return 12
    return 1000


def profile(q, spec=None, cell=None, wall=False):
    high = spec is None
    misses = tuple(loss(wall, high, e) for e in LEVELS)
    raw = [(0,)*len(LEVELS)]
    rows = []
    for j in range(1, q+1):
        if high:
            v = [max(0, j-m) for m in misses]
        else:
            z, y, left, right = spec
            stop = cell+(z-1)*K
            h = j*K//2
            inside = sum(-h <= w < h for w in range(cell, stop+1, K))
            a = arm(j, -cell-1, y, left)
            b = arm(j, stop, y, right)
            v = [max(j-m, x+t+inside*(e <= y), old) for e, x, t, m, old in
                 zip(LEVELS, a, b, misses, raw[-1])]
        raw.append(v)
        row = [v[i]+(raw[max(0, j-2)][i+D]+1)//2 for i in range(D)]
        row[0] = max(row[0], j, 2*j-(4 if wall else 2))
        rows.append(tuple(row))
    return tuple(rows)


@lru_cache(None)
def low_profiles(q):
    tables = set()
    for i, (wall, spec) in enumerate(starts()):
        for k in range(-q*K//2, q*K//2):
            tables.add(profile(q, spec, k, wall))
    assert i+1 == 114
    return tables


def after(l, j):
    # l is an integer in hundredths of a separation.
    t = (l*10-3465)//1000  # L-2sqrt(3) > (10l-3465)/1000
    k = ceiling(l-540, 100)-1
    c, p, r, _ = counts(F(l, 100), j, 0)
    p = min(p, t)
    assert t >= r and k+max(0, j-12) >= r and k+max(0, j-4) >= p
    base = []
    both = []
    for d in DEP:
        a = c if not d else p if d <= 732 else r if d <= 1732 else 0
        if d == 0:
            cross = max(k+2, 2*j-4)+max(j, 2*j-4)
            merged = ceiling(l*10-1732, 1000)+1
        else:
            cross = k+max(0, j-4 if d <= 866 else j-12 if d <= 1732 else 0)
            merged = ceiling(l*10-2*max(d, 866), 1000)-1
        base.append(a)
        both.append(max(a, min(merged, cross)))
    return base, both


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def lower(l, q, price):
    high = profile(q)
    lows = low_profiles(q)
    active = [[(i, w) for i, w in enumerate(row) if w] for row in price]
    cheap = [None]*(q+1)
    cheap[0] = 0
    for table in lows:
        total = 0
        for j, (row, ws) in enumerate(zip(table, active), 1):
            total += sum(w*row[i] for i, w in ws)
            if cheap[j] is None or total < cheap[j]:
                cheap[j] = total
    first = [0]
    for row, ws in zip(high, price):
        first.append(first[-1]+dot(row, ws))
    post, opp = 0, 0
    options = []
    for a in range(q, -1, -1):
        options.extend((2*cheap[a]+opp, first[a]+cheap[a]+post, 2*first[a]+post))
        if a:
            v, u = after(l, a)
            post += dot(v, price[a-1])
            opp += dot(u, price[a-1])
    return min(options)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    assert 3*577**2 < 1000**2 and 1732**2 < 3*10**6
    rows = json.loads(Path(__file__).with_name("j120_passages.json").read_text())
    start = 1600
    for data in rows:
        l, u = data["l"], data["u"]
        assert type(l) is type(u) is int and l == start < u <= 1700
        start = u
        q = len(data["price"])
        assert 12 <= q <= 13 and l-100*q >= 347
        s, V = trial(data), Potential(data)
        nodes, level, weights = cover(data, V, size=q, depths_milli=DEP)
        charge = lower(l, q, data["price"])
        bound = F(120*data["p"]+4*weights-2*charge, Q)-V.energy
        print(l, u, q, "profiles", len(low_profiles(q)), "boxes", nodes, level,
              "charge", charge, "upper x100", -(-bound*100//1), "trial x100", s*100//1)
        assert bound < s
    assert start == 1700
    print("strict comparison through 1/16")


if __name__ == "__main__":
    main()
