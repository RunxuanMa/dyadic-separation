"""Integer interval verification of the sign on the off-center zero curve.

Coordinates in units 1/Q, fields and logarithms in units 1/W.
No numerical library is used.
"""
from functools import lru_cache
from math import isqrt

assert __debug__
Q, W = 1 << 22, 1 << 60
B = Q // 2


def plus(*values):
    return tuple(map(sum, zip(*values)))


def neg(x):
    return -x[1], -x[0]


def scale(x, a, b):
    assert a >= 0 and b > 0
    return a*x[0]//b, -((-a*x[1])//b)


def mul(x, y):
    t = (x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1])
    return min(t)//W, -((-max(t))//W)


def root(n):
    u = isqrt(n)
    return u, u+1


SQ3 = root(3*W*W)


def log2range(a, b):
    """1 <= a/b <= 2, 22 positive terms and an explicit tail."""
    assert b <= a <= 2*b
    t = scale((W, W), a-b, a+b)
    t2 = mul(t, t)
    out = (0, 0)
    for j in range(22):
        out = plus(out, scale(t, 2, 2*j+1))
        t = mul(t, t2)
    assert 18*W < 8*45*3**45
    return plus(out, (0, 1))


LOG2 = log2range(2, 1)


def logratio(a, b):
    assert a >= b > 0
    n = (a//b).bit_length()-1
    return plus(scale(LOG2, n, 1), log2range(a, b << n))


@lru_cache(None)
def part(x, y):
    d = root((x*x+y*y)*(W//Q)**2)
    if x:
        a = logratio(y*(W//Q)+d[0], x*(W//Q))[0]
        b = logratio(y*(W//Q)+d[1], x*(W//Q))[1]
        f = scale((a, b), x, Q)
    else:
        f = (0, 0)
    p = plus(scale(d, y, Q), scale(f, x, Q))
    return d, f, p


@lru_cache(None)
def point(u, v):
    assert 0 <= u <= B and 0 <= v <= B
    xx = yy = xy = ax = ay = (0, 0)
    for i in (-1, 1):
        for j in (-1, 1):
            x, y = B+i*u, B-j*v
            d, f, p = part(x, y)
            _, g, q = part(y, x)
            xx, yy = plus(xx, f), plus(yy, g)
            xy = plus(xy, d if i == j else neg(d))
            ax = plus(ax, p if i == 1 else neg(p))
            ay = plus(ay, q if j == 1 else neg(q))
    return plus(mul(SQ3, ax), ay), xx, yy, xy


def visit(u, v, w, level, stats):
    # u=x-1/2, v=1/2-y, square [u,u+w] x [v,v+w].
    if 100*max(u+w, v+w) <= Q:
        stats[0] += 1
        return level
    if point(u+w, v)[0][1] < 0 or point(u, v+w)[0][0] > 0:
        stats[1] += 1
        return level
    _, xx, _, xy = point(u, v)
    yy = point(u+w, v+w)[2]
    test = plus(mul(SQ3, plus(xx, neg(yy))), neg(scale(xy, 2, 1)))
    if test[1] < 0:
        stats[2] += 1
        return level
    assert w > 1, (u, v, test)
    w //= 2
    return max(visit(u+i, v+j, w, level+1, stats)
               for i in (0, w) for j in (0, w))


def main():
    assert point(31*Q//100, B)[0][0] > 0
    near = point(Q//100+1, Q//100+1)
    center = point(0, 0)
    for i in (1, 2):
        assert 2*near[i][0] >= 3*W and center[i][1] < 2*W
    stats = [0, 0, 0]
    level = visit(0, 0, B, 0, stats)
    print("depth", level, "near-center, excluded, negative leaves", stats)


if __name__ == "__main__":
    main()
