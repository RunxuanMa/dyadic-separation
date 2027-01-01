"""Integer star and signed work identities, and barycentric ray tests.

Use (i,sqrt(3)*j)/2 as reference position. A velocity is (u,sqrt(3)*v).
No assumption that the test velocities are optimal. No floating point.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def stars(m, k, phase, rng):
    star = ((-2, 0), (2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1))
    pts = [(i, j) for i in range(2*m+1) for j in range(k+1)
           if (i+j) % 2 == phase]
    vel = {p: (rng.randint(-7, 7), rng.randint(-7, 7)) for p in pts}
    moment = count = 0
    signed = work = 0
    for i, j in pts:
        u, v = vel[i, j]
        h, w = 2*m, k
        bx = by = xx = xy = yy = px = py = 0
        degree = 0
        for a, b in star:
            x, y = i+a, j+b
            if (x, y) not in vel:
                continue
            degree += 1
            twice = 2
            if b == 0 and j in (0, w):
                twice = 1
            if b and (i in (0, h) or x in (0, h)):
                twice = 4
            bx += twice*a
            by += twice*b
            xx += twice*a*a
            xy += twice*a*b
            yy += 3*twice*b*b
            # p(X,Y) = 11 + 2 X + 3 sqrt(3) Y
            p4 = 44+2*(i+x)+9*(j+y)
            px += twice*a*p4
            py += twice*b*p4
            if (i, j) < (x, y):
                r, s = vel[x, y]
                signed += twice*p4*(a*(r-u)+3*b*(s-v))
        work -= px*u+3*py*v
        bound = (i in (0, h))+(j in (0, w))
        if bound:
            count += 1
        assert bx == ((i == 0)-(i == h))*(6 if j in (0, w) else 12)
        assert by == ((j == 0)-(j == w))*(6 if i in (1, h-1) else 4)
        if 2 <= i <= h-2 and 0 < j < w:
            assert degree == 6 and (xx, xy, yy) == (24, 0, 24)
            assert px == 48 and py == 72
            moment += 1
    assert work == signed
    return len(pts), count, moment


def rays(rng):
    # L is a multiple of 5. Build shifted triples with zero centroid.
    e = (Q(3, 5), Q(4, 5))
    L = 5*rng.randint(200, 3500)
    p = rng.randrange(-800, 800), rng.randrange(-800, 800)
    q = tuple(int(p[i]+L*e[i]) for i in range(2))
    def triple(z):
        a, b = rng.randint(-2, 2), rng.randint(-2, 2)
        return [(z[0]+dx, z[1]+dy) for dx, dy in
                ((-3+a, 1), (3, 1+b), (-a, -2-b))]
    P, Qs = triple(p), triple(q)
    w, a, b = (rng.randint(-50000, 50000) for _ in range(3))
    def U(z):
        return a-w*z[1], b+w*z[0]
    def dot(x, y):
        return x[0]*y[0]+x[1]*y[1]
    def diff(x, y):
        return (x[0]-y[0], x[1]-y[1])
    delta = {z: (rng.randint(-99, 99), rng.randint(-99, 99)) for z in P+Qs}
    def v(z):
        return tuple(U(z)[i]+delta[z][i] for i in range(2))
    raw = centred = Q(0)
    for i, j in product(P, Qs):
        d = diff(j, i)
        aij = diff(v(j), v(i))
        bij = diff(delta[j], delta[i])
        assert dot(d, aij) == dot(d, bij)
        raw += dot(e, aij)
        centred += dot(e, bij)
        # |e - d/L| <= 20/L. Using d/L instead of d/|d|
        # costs at most another 20/L by the reverse triangle inequality.
        u = tuple(L*e[k]-d[k] for k in range(2))
        assert dot(u, u) <= 400
    assert centred == raw


if __name__ == "__main__":
    rng = Random(37012)
    samples = [stars(m, k, e, rng)
               for m, k, e in product(range(3, 29), range(3, 29), range(2))]
    print("boxes, vertices, boundary vertices, interior moments",
          len(samples), *map(sum, zip(*samples)))
    for trial in range(1000):
        rays(rng)
    print("rigid cancellation tests", trial+1)
