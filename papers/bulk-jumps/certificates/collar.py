"""Exact finite regressions for the moment and oblique-cut arguments."""
from fractions import Fraction as Q
from itertools import combinations, product


def moment():
    # Each edge carries l times (endpoint - start), allowing a general
    # length by absorbing the inverse length into l. The scalar torque is
    # computed at the vertices, independently of the sliced resultant.
    for sign in (-1, 1):
        pts = [(Q(x, 9), sign*Q(y, 13))
               for x, y in ((0, 0), (5, 2), (7, 2), (3, 10), (2, -3))]
        edges = [(i, j, Q(1+i+3*j, 17))
                 for i, j in combinations(range(len(pts)), 2)]
        gx = [Q(0)]*len(pts)
        gy = gx.copy()
        for i, j, l in edges:
            for p, q in ((i, j), (j, i)):
                gx[p] += l*(pts[q][0] - pts[p][0])
                gy[p] += l*(pts[q][1] - pts[p][1])
        for k in range(-24, 25):
            t = Q(2*k+1, 52)
            A = B = H = Q(0)
            for i, j, l in edges:
                x, y = pts[i]
                u, v = pts[j]
                if min(y, v) < t < max(y, v):
                    A += l*(u-x)*(1 if v > y else -1)
                    B += l*abs(v-y)
                    H += l*abs(v-y)*(x+(u-x)*(t-y)/(v-y))
            ids = [i for i, (_, y) in enumerate(pts) if y < t]
            assert A == sum(gx[i] for i in ids)
            assert B == sum(gy[i] for i in ids)
            assert H-t*A == sum(pts[i][0]*gy[i]-pts[i][1]*gx[i] for i in ids)


def cone():
    # If A(v)>B(v)/20+100F and t<=v, write
    # A(v)=B(v)/20+100F+u and A(t)=A(v)-F+w with u,w>=0.
    for B, F, u, w in product((Q(0), Q(1)), repeat=4):
        Av = B/20+100*F+u
        At = Av-F+w
        Bt_max = B+4*(At-Av)+5*F
        assert 25*At >= Bt_max
        assert At - Q(4, 1000)*Bt_max >= Q(9, 10)*At
        assert At-F >= Q(98, 100)*At
    # Squares of the two oblique projections recover the vertical square.
    for j in range(1, 21):
        k = Q(1, 2**j)
        for x, y in product(range(-4, 5), repeat=2):
            a, b = k*x+y, 2*k*x+y
            assert 2*a-b == y
            assert 5*(a*a+b*b)-y*y == (a+2*b)**2
    # The two powers in a^3+sqrt(d/(ma)) agree at a=(d/m)^(1/7).
    for e in (Q(0), Q(1, 40)):
        t = (1-e)/7
        assert (1-e-t)/2 == 3*t
        assert 2*(1-e)/5 > Q(1, 3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    moment()
    cone()
    print("CollarStress and StartingCuts: moments, cone constants, tilts and powers OK.")
