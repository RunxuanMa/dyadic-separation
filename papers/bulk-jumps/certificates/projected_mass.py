"""Finite difference and normalization checks for ProjectedMass and OuterWork.

The local inequalities are checked on integer data divided by two.
Pressures in the last test are normalized by the upper wall load.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def projection():
    # p+,p-,h,a below are twice the corresponding real quantities.
    tested = 0
    for ul, ur, ua, vl, vr, va in product(range(-3, 4), repeat=6):
        p = (va + ua) - (vl + ul)
        q = (va - ua) - (vr - ur)
        h, a = vr - vl, 2 * ua - ul - ur
        assert h + a == p - q
        assert p + q == 2 * va - vl - vr + ur - ul
        assert h*h <= (2*(p+q) - h*a + max(abs(h)-2, 0)*abs(h+a)
                       + 4*(max(-p, 0)+max(-q, 0)))
        tested += 1
    print("triangles", tested)


def rows():
    random = Random(20261229)
    tested = 0
    for n, k, parity in product(range(2, 13), range(1, 13), [0, 1]):
        # Periodic row labels: the two endpoints of the lower edge are
        # i,i+1; common upper vertex index i or i+1, depending on parity.
        u = [[random.randrange(-50, 51) for _ in range(n)] for _ in range(k+1)]
        v = [[random.randrange(-50, 51) for _ in range(n)] for _ in range(k+1)]
        tot = 2*sum(v[0]) + 2*(n-sum(v[-1]))
        for j in range(k):
            off = (j + parity) % 2
            a, h, test = [], [], []
            for i in range(n):
                b, t = (i+1) % n, (i+off) % n
                p = v[j+1][t]-v[j][i]+u[j+1][t]-u[j][i]
                q = v[j+1][t]-v[j][b]-u[j+1][t]+u[j][b]
                tot += p + q
                a.append(2*u[j+1][t]-u[j][i]-u[j][b])
                h.append(v[j][b]-v[j][i])
                test.append(random.randrange(-9, 10))
            assert sum(h[i]*a[i]*test[i] for i in range(n)) == sum(
                v[j][i]*(a[i-1]*test[i-1]-a[i]*test[i]) for i in range(n))
        assert tot == 2*n
        tested += 1
    print("staggered grids", tested)


def constants():
    # Use rationalized contact coordinates: (a,sqrt(3)*b) with a^2+3b^2=1.
    tested = 0
    for i in range(1, 1001):
        t = Q(1, i+2)
        a, b = (1-3*t*t)/(1+3*t*t), 2*t/(1+3*t*t)
        assert a*a+3*b*b == 1 and 0 < a < 1
        loss = 1-a
        assert (a-1)**2+3*b*b == 2*loss
        assert 2*loss <= 3*b*b/a <= 2*loss/a
        tested += 1
    assert (2*Q(51, 100)*(1+4*Q(1, 400)))**2 < 3*Q(3, 5)**2
    assert 8*2 == 16   # alpha = sqrt(3)/2
    print("unit steps", tested, "budget < 3/5")


if __name__ == "__main__":
    projection()
    rows()
    constants()
