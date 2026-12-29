"""Exact constants and potential certificate for J120-cells-zh.md.

Run from any directory with the Python standard library. No solver is used.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

U = 256000000
M = 10**7
L = F('9.643434')
C = L/2
P = F('49.7933')
a = F('1.0383881')
b = F('.001192616')
j = F(7, 36)
d = 12*b
A = a+j*d
K = A/4-j*d/3
PI, pi = F('3.141592654'), F('3.141592653')
lo, hi = F('.8660254037'), F('.8660254039')  # sqrt(3)/2


def measure():
    rows = [tuple(map(int, line.split())) for line in
            Path(__file__).with_name('j120_wall_measure.txt').read_text().splitlines()]
    assert len(rows) == 123 and sum(w for x, y, w in rows) == 120*M
    assert all(0 <= y <= x <= C*U and w > 0 for x, y, w in rows)
    return rows


def potential():
    rows = measure()
    # Unmerged orbits. The order of coordinates is immaterial on an axis.
    pts = [(i*r, k*s, w) for x, y, w in rows for r, s in [(x, y), (y, x)]
           for i in (1, -1) for k in (1, -1)]
    den = 8*M*U*L
    assert den.denominator == 1
    den = int(den)

    def lower(x, y):
        return sum(w*isqrt((x-r)**2+(y-s)**2) for r, s, w in pts)

    energy = F(sum(w*lower(x, y) for x, y, w in rows), 2*M*den)
    assert energy > F('4060.2038')
    # Bilinear interpolation of V, using its separate convexity. For g
    # subtract the convex quartic, so the grid correction is a*h^2/2.
    h = C/256
    assert (h*U).denominator == 1
    step = int(h*U)
    correction = a*h*h/2
    assert correction < F('.00019')
    least = 10**50
    for i in range(257):
        x = i*step
        X = F(x*x, U*U)
        for k in range(i+1):
            y = k*step
            Y = F(y*y, U*U)
            test = (P+a*(X+Y)-b*(X*X+6*X*Y+Y*Y)-correction)*den
            least = min(least, int(test)-lower(x, y)-8*120*M)
    assert least > den//4000
    print("123 orbits, 33153 nodes, E > 4060.2038, potential clearance > 1/4000")


def Fwall(t):
    u = (C-t)**2
    return K+a*(u+C*C)-b*(u*u+6*C*C*u+C**4)


def Dwall(t):
    # Upper for nonnegative values.
    return C/lo*(A-2*b*C*C-6*b*(C-t)**2)


def T(t):
    return Fwall(t)/2 + Dwall(t)/6


def cells():
    assert lo**2 < F(3, 4) < hi**2
    # Integral in the removed strip [1/4,1/2]. Convexity of the area
    # cap as a function of depth bounds each shorter strip by its chord.
    # A left sum bounds the area; r_f is rounded upward.
    n = 128
    rem = 0
    for i in range(n):
        t = F(1, 4)+F(i, 4*n)
        rem += F(isqrt(int((F(1, 3)-t*t)*10**24))+1, 10**12)/(2*n)
    assert rem < lo/4
    assert F('.521')**2 > F(1, 3)-F(1, 16)
    assert F(4, 3)*F('.521')*(F(1, 12)-(F(1, 8)-F(1, 64))/3) < lo*j/4
    # Full chord at depth 1/4 for the weighted area.
    assert F(1, 3)-F(1, 16)-F(1, 16) > j
    # At a corner the two positive error budgets are e1,e2.
    e1 = hi/12-(2-2*hi)/4
    e2 = j*hi/4-5*pi/384
    assert 0 < e1 < F('.00519') and 0 < e2 < F('.0012')
    assert 3*A*e2/lo < F('.005')
    assert hi/4-e1 > F('.2113')
    assert (hi/4-e1)/hi > F('.244')
    assert F('0.25')+e1/lo < F('.256')
    assert 120-F(209**2, 482)/lo > F('15.3558')
    assert F('14.5')+4*F('.256')-F('15.3558') < F('.169')
    assert 3*A-d/3-2*d*C*C > 0
    assert a-8*b*C*C > 0 and A-8*b*C*C > 0
    assert F('.36')*(A-2*b*F('.36')) > A/3
    assert A*(PI/3/lo-1) < F('.22')
    assert 2*F('.36') < 1
    top = A*2*C*C-8*b*C**4
    assert top < F('43.4')
    assert (e1*F('43.4')+3*A*e2)/lo < F('.27')
    print("cell sectors, two strip corrections, quartic and center bounds verified")


def ranks():
    assert C < 6*lo and F('.536')*(1+lo) > 1
    assert Fwall(0) > F('43.3') and Fwall(C) > F('23.7')
    assert Dwall(C) < F('5.5') and 12*b*C*C/lo < F('.39')
    assert F('.39')/6+F('5.5')/4 < F('1.45')
    assert 2*F('.39')/64 < F('.013')
    assert a-12*b*C*C-2*b*C/lo > 0
    assert C*(a-8*b*C*C) < 4
    assert 4*F('.536')*5 < 11 and F('23.7')-11 > 12
    # T(1)-T(u) has a negative Dwall difference, so lo gives a lower bound.
    assert T(1)-T(F('1.18')) > F('.55') and T(1)-T(3) > 4
    for t in [F('.03'), F(1)]:
        assert F('20.2')*t-11*t*t > F('.55')
    assert F('43.3')/2-F('1.45') >= F('20.2')
    # Two occupied rays. Angle at most pi/4+.051 < .84.
    assert F('1.18')**2+F('.05')**2 < F('1.182')**2
    assert F('.051')-F('.051')**3/6 > F('.05')
    assert PI/4+F('.051') < F('.84')
    z = F('.84')
    assert 1-z*z/2+z**4/24-z**6/720 > F('.66')
    assert F('1.155')**2 > F(4, 3)
    for x in [1, F('1.182')]:
        for y in [1, F('1.155')]:
            assert x*x+y*y-2*F('.66')*x*y < 1
    assert pi/12-(PI/18-lo/6)-F('.051')/12 > F('.227')
    assert 2*A*(C-F('.03'))**2-8*b*C**4-A/3 > 42
    assert (F('.227')-hi/4)*42/hi > F('.50')
    assert F('.005')+F('.013')+F('1.45')*F('.03')+11*F('.03')**2 < F('.10')
    assert F('.55')-F('.27')-F('.013') > F('.25')
    # Integral bounds and the rank sums at 26 shallow sites.
    I = L*L/lo*(2*A*C*C/3-b*C**4*(F(2, 5)+F(2, 3)))
    B = 4*L*C/(12*lo)*(A-4*b*C*C)
    B0 = 120*(P-K)-F('4060.2038')+I+B
    assert B0 < F('3559.556')
    # Subtract the corner duplicate using the lower bound on D(0).
    duplicate = Fwall(0)/4+C/(6*hi)*(A-8*b*C*C)
    for m in range(5):
        U0 = B0+sum(T(i//8) for i in range(26+m))-m*duplicate
        if m < 4:
            assert U0 < F('4056.31')
            assert U0+F('.22')+m*F('.283') < F('4058.2')
        else:
            assert U0 < F('4058.91')
            assert U0+F('.22')+4*F('.283')-4 < F('4058.2')
            assert U0+F('.22')-4*F('.25') < F('4058.2')
        print("corner count", m, "upper before corrections x1000", int(U0*1000)+1)
    assert F('9.643433249216801') < L
    print("at most 26 shallow sites: score < 4058.2")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    cells()
    ranks()
    potential()
