"""Exact checks of the doubling construction in TwoVacancies.

An axial point (a,b) has twice-Cartesian coordinates (2a+b, sqrt(3)b).
A normal displacement contributes (sqrt(3) u, v)/scale to these coordinates.
All calculated signs are in the ordered ring Z[sqrt(3)].
"""
from itertools import combinations
from math import isqrt


STEPS = [(1, 0), (0, 1), (-1, 1)]


def nonnegative(a, b):
    if b < 0:
        return a >= 0 and a*a >= 3*b*b
    return a >= 0 or a*a <= 3*b*b


def triangle(corners):
    # The three straight sides have directions (1,0), (0,1), (1,-1).
    x, y = zip(*corners)
    z = [a+b for a, b in corners]
    return {(a, b) for a in range(min(x), max(x)+1)
            for b in range(min(y), max(y)+1) if min(z) <= a+b <= max(z)}


def double(corners):
    return tuple((a[0]+b[0]-c[0], a[1]+b[1]-c[1])
                 for a, b, c in ((corners[i-2], corners[i-1], corners[i])
                                 for i in range(3)))


def wing(a, b, c, p, length, epsilon):
    # Coordinates in which a,b are the old base, c is the old apex.
    i, j = (b[0]-a[0])//length, (b[1]-a[1])//length
    t = 2*i+j
    assert t*t+3*j*j == 4
    sign = 1 if i*(c[1]-a[1])-j*(c[0]-a[0]) > 0 else -1
    u, v = p[0]-a[0], p[1]-a[1]
    row = -sign*(i*v-j*u)
    # Projection on the unit base tangent, with x measured from its midpoint.
    x4 = (2*u+v)*t+3*v*j-2*length
    assert 1 <= row <= length and abs(x4) <= 2*length
    h, rem = divmod(epsilon*(64*length-32*row+x4), 512*length)
    assert rem == 0 and epsilon < 20*h < 5*epsilon
    return (-j*h*sign, t*h*sign)


def verify(limit):
    scale = 20*(1 << (31*limit+20))
    corners = ((0, 0), (1, 0), (0, 1))
    absent = set(corners[:2])
    moves = {corners[2]: (0, -scale//10)}
    eps = scale//4096
    length = 1
    while True:
        assert moves.keys() | absent == triangle(corners)
        assert not moves.keys() & absent
        assert len(moves)+2 == (length+1)*(length+2)//2
        assert eps*(1 << (30*length)) >= scale
        cost = sum(isqrt(3*u*u+v*v)+1 for u, v in moves.values())
        assert 5*cost < scale
        pairs = 0
        for a, b in moves:
            for i, j in STEPS + [(-x, -y) for x, y in STEPS]:
                q = a+i, b+j
                if q in absent or (q in moves and q < (a, b)):
                    continue
                x, y = moves[a, b]
                X, Y = moves.get(q, (0, 0))
                u, v = X-x, Y-y
                rational = (4*scale*scale+3*u*u+v*v-4*(scale+eps)**2)
                radical = 2*scale*((2*i+j)*u+j*v)
                assert nonnegative(rational, radical)
                pairs += 1
        print(f"side={length:3} sites={len(moves):5} contacts={pairs:5}")
        if length == limit:
            break
        enlarged = double(corners)
        for a, b in combinations(corners, 2):
            c, = set(corners) - {a, b}
            d = (a[0]+b[0]-c[0], a[1]+b[1]-c[1])
            for point in triangle((d, a, b)) - triangle(corners):
                assert point not in moves
                moves[point] = wing(a, b, c, point, length, eps)
        eps, rem = divmod(eps*eps, (1 << 16)*length*length*scale)
        assert rem == 0
        corners = enlarged
        length *= 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify(64)
