"""Integer checks for ShortObservations and ShortExterior.

Coordinates are (i,sqrt(3)*j)/2 and velocity variables (u,sqrt(3)*w).
A full column rank modulo a prime certifies full column rank over Q.
The asymptotic constants in the proofs do not depend on these finite tests.
"""
from itertools import product

MOD = 1000003
STEPS = [(2, 0), (-2, 0), (1, 1), (-1, 1), (1, -1), (-1, -1)]


def vertices(m, h, phase):
    return {(i, j): a*2 for a, (i, j) in enumerate(
        (i, j) for j in range(h+1) for i in range((phase+j) % 2, 2*m+1, 2))}


def rank(m, h, phase, omit=(), use_h=None):
    pts = vertices(m, h, phase)
    pivots = {}

    def add(d):
        while d:
            key = min(d)
            value = d[key] % MOD
            if not value:
                d.pop(key)
                continue
            if key not in pivots:
                inv = pow(value, -1, MOD)
                pivots[key] = {i: z*inv % MOD for i, z in d.items() if z % MOD}
                return
            for i, z in pivots[key].items():
                d[i] = (d.get(i, 0)-z*value) % MOD

    for (i, j), p in pts.items():
        if i in (0, 2*m):
            add({p: 1})
        if j == 0:
            add({p+1: 1})
        for a, b in [(1, -1), (-1, -1), (-2, 0)]:
            if not b and not (use_h(i, j) if use_h else (i % 2 and j not in omit)):
                continue
            if (i+a, j+b) in pts:
                q = pts[i+a, j+b]
                add({p: a, p+1: 3*b, q: -a, q+1: -3*b})
    return len(pts)*2-len(pivots)


def obstruction(m, h):
    assert h % 2 == 0
    pts = vertices(m, h, 1)
    vel = {}
    for i, j in pts:
        p = (i-1-j)//2
        r, s = 1-2*(p % 2), 1-2*((p+j) % 2)
        # 3 times the velocity in the text
        u, w = 3*(r+s)//2, (r-s)//2
        vel[i, j] = u, w
        assert u or w
        if i in (0, 2*m):
            assert u == 0
        if j in (0, h):
            assert w == 0
    for (i, j), (u, w) in vel.items():
        for a, b in STEPS:
            if (i+a, j+b) in vel:
                r, s = vel[i+a, j+b]
                assert bool(a*(r-u)+3*b*(s-w)) == (b == 0 and i % 2 == 1)
    return len(vel)


def stars(m, h, phase):
    pts = vertices(m, h, phase)
    count = 0
    for i, j in pts:
        sx = sy = xx = xy = yy = 0
        for a, b in STEPS:
            if (i+a, j+b) not in pts:
                continue
            t = 1
            if b and (i in (0, 2*m) or i+a in (0, 2*m)):
                t = 3
            if not b:
                t = (i % 2)*(1 if j in (0, h) else 2)
            sx += a*t
            sy += b*t
            xx += a*a*t
            yy += 3*b*b*t
            xy += a*b*t
        assert sx == ((i == 0)-(i == 2*m))*(3 if j in (0, h) else 6)
        assert sy == ((j == 0)-(j == h))*(
            3 if i in (0, 2*m) else 4 if i in (1, 2*m-1) else 2)
        if 2 <= i <= 2*m-2 and 0 < j < h:
            assert (xx, xy, yy) == (4+16*(i % 2), 0, 12)
            count += 1
    return len(pts), count


if __name__ == "__main__":
    cases = list(product(range(3, 18), range(3, 18), (0, 1)))
    assert all(rank(*x) == 0 for x in cases)
    print("full-rank strips:", len(cases))
    assert rank(2, 2, 0) and rank(2, 2, 1) and rank(6, 2, 0)
    print("missing pivots in three shallow cases:",
          rank(2, 2, 0), rank(2, 2, 1), rank(6, 2, 0))
    print("opposite deletion, nonzero sites:",
          sum(obstruction(m, h) for m in range(2, 27) for h in range(2, 28, 2)))
    tests = [stars(*x) for x in product(range(2, 31), range(2, 31), (0, 1))]
    print("rectangles, stars, interior moments:", len(tests), *map(sum, zip(*tests)))
