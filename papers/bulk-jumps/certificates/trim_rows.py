"""Exact star residual at every point, after erasing arbitrary short rows.
The coordinates in the calculation are twice x and y/alpha. Edge
coefficients are multiplied by m, so an O(1/m) residual is O(1).
"""
from itertools import product
from random import Random
from short_observations import vertices, STEPS, rank


def fold(j, h):
    return h-abs(j % (2*h)-h)


def weight(i, j, a, b, m, h, erase):
    if not b:
        return 0 if i % 2 == 0 or j in erase else m*(1 if j in (0, h) else 2)
    if i in (0, 2*m) or i+a in (0, 2*m):
        return 3*m
    # distance from the nearer vertical wall, in quarter units
    if 2*i+a > 2*m:
        i, a = 2*m-i, -a
    j0 = j-(i-1)*a*b
    if fold(j0, h) in erase:
        return m+2*max(0, min(m, 2*m-5*(2*i+a)))
    return m


def star_check(m, h, phase, erase):
    assert m >= 20
    pts = vertices(m, h, phase)
    assert all((phase+j) % 2 for j in erase)
    res = changed = 0
    for (i, j) in pts:
        sx = sy = 0
        for a, b in STEPS:
            if (i+a, j+b) not in pts:
                continue
            t = weight(i, j, a, b, m, h, erase)
            assert t == weight(i+a, j+b, -a, -b, m, h, erase)
            if b:
                assert m <= t <= 3*m
                changed += t > m and min(i, i+a, 2*m-i, 2*m-i-a) >= 1
            else:
                assert (t == 0) == (i % 2 == 0 or j in erase)
            sx += a*t
            sy += b*t
        if i in (0, 2*m):
            assert sx == (1 if i == 0 else -1)*m*(3 if j in (0, h) else 6)
            sx = 0
        if j in (0, h):
            assert m <= (1 if j == 0 else -1)*sy <= 6*m
            sy = 0
        if i in (1, 2*m-1):
            assert sx == 0 and sy == 0
        res = max(res, abs(sx), abs(sy))
    assert res <= 40 and changed <= 20*m*len(erase)*(1+m//h)
    return len(pts), changed, res


if __name__ == "__main__":
    rng = Random(4096)
    tests = []
    for m, h, e in product([20, 28, 61, 101], [5, 6, 27, 44, 73], (0, 1)):
        sh = [j for j in range(h+1) if (e+j) % 2]
        for omit in [sh[:1], sh[-1:], sh, sh[::2], [], rng.sample(sh, len(sh)//2)]:
            tests.append(star_check(m, h, e, set(omit)))
    print("boxes, stars, modified directed rays, max scaled residual:",
          len(tests), sum(x[0] for x in tests), sum(x[1] for x in tests),
          max(x[2] for x in tests))
    tested = 0
    for m, h, e in product(range(5, 18), [10, 13], (0, 1)):
        for j in range(1-e, h+1, 2):
            assert rank(m, h, e, {j}) == 0
            tested += 1
    print("full ranks after one arbitrary short-row omission:", tested)
