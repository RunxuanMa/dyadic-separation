"""Exact exclusion of a 115-site template, with the last five points arbitrary.

Run python3 scripts/check_j120_posts.py. Only integer tests are used.
"""
from itertools import combinations, product
import json
from math import isqrt
from pathlib import Path

D = 10**18
U = D*D
LEVELS = (963700, 963955, 964300, 964900, 966400, 980000, 1016000)
COUNT = 120
# Closed boxes in thousandths. Indices start at 0.
BOX = {
    71: (390, 431, 898, 925),
    81: (259, 333, 617, 650),
    92: (169, 229, 438, 491),
    102: (92, 119, 259, 295),
    110: (22, 61, 0, 13),
}
POSTS = tuple(i for i in range(COUNT) if i not in BOX)


def up(a, b):
    assert b > 0
    return -(-a//b)


def root(a):
    return isqrt(a)+1


def sq(p, q):
    return (p[0]-q[0])**2+(p[1]-q[1])**2


def load():
    def integers(x):
        if type(x) is list:
            for y in x:
                integers(y)
        else:
            assert type(x) is int
    obj = json.loads(Path(__file__).with_name("j120_posts.json").read_text())
    for y in obj.values():
        integers(y)
    assert len(POSTS) == 115
    posts = obj["posts"]
    assert len(posts) == COUNT and all(len(x) == 3 for x in posts)
    assert all(0 <= v <= 10**9 for row in posts for v in row)
    p = [(x*(D//10**9), y*(D//10**9)) for x, y, _ in posts]
    r = [s*(D//10**9) for x, y, s in posts]
    assert max(r) < D//100
    return p, r, obj["duals"], obj["tests"], obj["peaks"]


def table(a, den):
    assert D % den == 0 and len(a) == COUNT
    assert all(len(row) == 2 and 0 <= min(row) <= max(row) <= den for row in a)
    return [(x*(D//den), y*(D//den)) for x, y in a]


def stats(z):
    vals = [sq(a, b) for a, b in combinations(z, 2)]
    assert len(vals) == 7140
    s = sum(map(isqrt, vals))
    return min(vals), s, s+len(vals)


def audit_templates(p, r, peaks):
    assert len(peaks) == 6
    for k, a in enumerate(peaks):
        z = table(a, 10**10)
        assert all(r[i] >= D//1000+root(sq(p[i], z[i])) for i in POSTS)
        m, lo, hi = stats(z)
        assert 9639**2*m < (1000*D)**2 < 9640**2*m
        assert 4044*D < lo < hi < 4046*D
        print("pattern", k+1, "floor score x 10^6", lo*10**6//D, hi*10**6//D)


def regions():
    boxes = {}
    for i, rect in BOX.items():
        l, r, a, b = [t*(D//1000) for t in rect]
        assert 0 <= l < r <= D and 0 <= a < b <= D
        assert ((r-l)**2+(b-a)**2)*LEVELS[-1]**2 < (D*10**5)**2
        boxes[i] = (l, r, a, b)
    for (l, r, a, b), (ll, rr, aa, bb) in combinations(boxes.values(), 2):
        assert r < ll or rr < l or b < aa or bb < a
    return boxes


def split(x, y, h):
    assert h % 2 == 0
    for i, j in product((0, h//2), repeat=2):
        yield x+i, y+j, h//2


def discard(p, r, level):
    # Every remaining free site has distance >= D*10^5/level - r_i from p_i.
    discs = []
    for i in POSTS:
        w = D*10**5-r[i]*level
        assert w > 0
        discs.append((*p[i], up(w*w, level**2)))

    def check(x, y, h):
        xx, yy = x+h, y+h
        for a, b, limit in discs:
            dx = max(a-x, xx-a)
            if dx**2 >= limit:
                continue
            dy = max(b-y, yy-b)
            if dx**2+dy**2 < limit:
                return True
        return False
    return check


def cover(p, r):
    boxes = regions()
    impossible = discard(p, r, LEVELS[-1])
    leaves = {i: [] for i in BOX}
    count = 0
    stack = [(0, 0, D)]
    while stack:
        x, y, h = stack.pop()
        count += 1
        if impossible(x, y, h):
            continue
        for i, (l, u, a, b) in boxes.items():
            if l <= x and x+h <= u and a <= y and y+h <= b:
                leaves[i].append((x, y, h))
                break
        else:
            assert h > D//16384, (x, y, h)
            stack.extend(split(x, y, h))
    print("square cover", count, [len(v) for v in leaves.values()])
    return leaves


def free_upper(leaves, blocked, v, g, a):
    best = None
    stack = leaves.copy()
    while stack:
        x, y, h = stack.pop()
        if blocked(x, y, h):
            continue
        # Convex, separable quadratic. Test the ends of each interval.
        bound = 0
        for b, t, c in zip((x, y), v, g):
            u = b-t
            bound += max(q*(c+a*q) for q in (u, u+h))
        if best is not None and bound <= best:
            continue
        if h <= D//8192:
            best = bound
        else:
            stack.extend(split(x, y, h))
    assert best is not None
    return best


def majorant(p):
    # U times the score of coordinates in [0,D]^2.
    base = 0
    g = [[0, 0] for _ in p]
    a = [0]*COUNT
    for i, j in combinations(range(COUNT), 2):
        q = sq(p[i], p[j])
        v = up(U, 2*isqrt(q))
        base += v*q+up(U*U, 4*v)
        a[i] += 2*v
        a[j] += 2*v
        for k in range(2):
            c = 2*v*(p[i][k]-p[j][k])
            g[i][k] += c
            g[j][k] -= c
    return base, g, a


def cap(p, r, level, dual, leaves, zero=False):
    if zero:
        base, g, a = 0, [[0, 0] for _ in p], [0]*COUNT
    else:
        base, g, a = majorant(p)
    den, contacts, walls = dual
    assert den > 0
    for i, j, value in contacts:
        assert i in POSTS and j in POSTS and i != j and value > 0
        w = D*value//(2*den)
        base += w*(sq(p[i], p[j])+(r[i]+r[j])**2-(D*10**5)**2//level**2)
        for k in range(2):
            c = 2*w*(p[i][k]-p[j][k])
            g[i][k] += c
            g[j][k] -= c
    for i, k, value in walls:
        assert i in POSTS and 0 <= k <= 3 and value > 0
        w = U*value//den
        l = k % 2
        base += w*(p[i][l] if k < 2 else D-p[i][l])
        g[i][l] += w if k < 2 else -w
    for i in POSTS:
        base += r[i]*root(sq(g[i], (0, 0)))+a[i]*r[i]**2
    if not zero:
        blocked = discard(p, r, level)
        for i in BOX:
            base += free_upper(leaves[i], blocked, p[i], g[i], a[i])
    return base


def no_spacing(p, r):
    # No separation assumed, even on the fixed sites.
    corners = list(product((0, D), repeat=2))
    s = sum(root(sq(p[i], p[j])) for i, j in combinations(POSTS, 2))
    s += 119*sum(r[i] for i in POSTS)
    s += 5*max(sum(root(sq(p[i], c)) for i in POSTS) for c in corners)
    return s+10*root(2*D*D)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    p, r, duals, tests, peaks = load()
    audit_templates(p, r, peaks)
    assert len(duals) == len(tests) == len(LEVELS)
    leaves = cover(p, r)
    bad = cap(p, r, LEVELS[0], duals[0], leaves, True)
    print("infeasibility certificate times 10^9", up(bad*10**9, U*D))
    assert bad < 0
    for j, level in enumerate(LEVELS):
        m, lo, _ = stats(table(tests[j], 10**8))
        assert m*level**2 > (D*10**5)**2
        if j+1 == len(LEVELS):
            hi = no_spacing(p, r)*U
        else:
            hi = cap(p, r, LEVELS[j+1], duals[j+1], leaves)
        print("level", level, "upper, lower x 1000", up(hi*1000, U*D), lo*1000//D)
        assert 20*(lo*U-hi) > 7*U*D
    print("all checks passed")


if __name__ == "__main__":
    main()
