"""Exact scalar checks for papers/paths/SquareTorus.md, using rational bounds."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt

SCALE = 10**20


def root(x, up=False):
    r = isqrt((x*SCALE**2)//1)
    return F(r+int(up), SCALE)


def check():
    assert __debug__
    amin, amax = root(F(3, 4)), root(F(3, 4), True)
    cmin, cmax = (1-amax)/2, (1-amin)/2
    count = 0
    for x, y, z in combinations_with_replacement(range(1, 5), 3):
        if z > x+y:
            continue
        n = 4*x*y-(x+y-z)**2
        ss = sum(min(1, t-1) for t in (x, y, z))
        tt = sum(min(1, max(0, t-2)) for t in (x, y, z))
        # Use the exact identity alpha/2 + kappa = 1/2 at tight vertices.
        if ss == 0:
            assert n == 3 and tt == 0
        else:
            assert n >= 16*(F(1, 2)+cmax*(ss+tt-1))**2
            assert n >= 16*(F(1, 2)+2*cmax*tt)**2
        count += 1
    assert amin**2 > 32*cmax**2
    assert 3*cmax < F(1, 4)  # Obtuse triangle with two long sides
    assert 1/(4*cmin) < F('3.74')
    assert (3*F('3.74'))**2 < 418
    print("angle and edge inequalities at", count, "ordered triples")
    r = F('.9979')
    assert r*r < 1-F(1, 2*11**2)
    assert amax/(r*(1+r)) < F('.435')
    assert F('.435')/11 < F('.04')
    assert F('.04')/(4*amin) < F('.012')
    x = F('1.04')
    assert (x*(6-x*x))**2 < 4*F('.52')**2*(4-x*x)**3
    assert F('1.04')*F('.435')**2/12 < F('.0164')
    m, k = 19, 11
    a2 = F(4*k*k, m*m+k*k)
    P2 = m*m*a2
    d0, d1 = m*(root(a2)-1), m*(root(a2, True)-1)
    f0 = (1+d0)*root(4-(1+d1)**2)/4-amax/2
    excess = P2-2*m*k*amin
    assert excess-4*k*f0 < F('.01590')
    assert 2*cmin-4*F('.012') > F('.0164')
    assert F('.0164')/(2*cmin) < F('.123')
    assert F('.877')**2 > 16*F('.12')**2*(4-F('.877')**2)
    e = F('.0342')
    assert F('.48')*e > F('.0164')
    h2 = F(m*m, m*m+k*k)
    assert h2 > F('.748')
    assert (1+1/(4*h2))/2 < F('.67')
    assert F(2*m*k, m*m+k*k) < F('.868')
    assert 6-F('.61')/h2 > F('5.18')
    assert F('1.89')*F('5.18')-9-F('5.18')**2/36 > 0
    assert F('.868')+10*e+F('4.02')*e**2 < F('1.22')
    print("row allowance times 10^9, rounded up", -(-(excess-4*k*f0)*10**9//1))
    for step in (1, -1):
        orbit = {(i % (2*m), (step*i) % (2*k)) for i in range(2*m*k)}
        assert len(orbit) == 418 and all((i+j) % 2 == 0 for i, j in orbit)
    print("two diagonal cycles of length 418, energy bounds incompatible")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
