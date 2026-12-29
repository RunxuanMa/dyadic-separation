"""Outward rational certificate for PathSupply and small exact row tests.

All numbers in the proof check use fractions and downward integer
square roots. The row enumeration is an independent finite regression.
"""

from fractions import Fraction as F
from itertools import product
from math import isqrt

assert __debug__

Z = 10**12
S0 = F(1732050807568, Z)
S1 = S0 + F(1, Z)
assert S0*S0 < 3 < S1*S1
TARGET = F(446, 1000)
Q = S0-1
R = (S1-1)/2


def root(x):
    z = isqrt(x.numerator*Z**2 // x.denominator)
    assert z*z*x.denominator <= x.numerator*Z**2 < (z+1)**2*x.denominator
    return F(z, Z)


def psi(x):
    if x <= F(1, 4):
        return 2*x
    return 1-2*(1-root(x))**2


def cost(x):
    assert 0 <= x <= 1
    return (9*root(x)+psi(x))/10


def ideal(i, t):
    # Units Q-1/2, then ordinary quarters.
    if not t:
        return F(0), [F(0)]*18
    d = min((2*i+t-1) % 4, (1-2*i-t) % 4)
    u = [F(1)]*(t+2-d)+[F(1, 2)]*(2*d)
    u += [F(0)]*(18-len(u))
    assert len(u) == 18
    assert (Q-F(1, 2))*u[0]+sum(u[1:])/4 == Q+F(t-1, 4)
    val = F(t//2, 2) + ((R if not i else F(1, 2)-Q/2) if t % 2 else 0)
    return min(S1+1, val), u


def budget(a, b, z):
    c = [cost(x+(y-x)*z) for x, y in zip(a, b)]
    return (Q-F(1, 2))*c[0]+sum(c[1:])/4


def certificate():
    # A zero path or one with at most thirteen jumps.
    paths = [ideal(0, 0)] + [ideal(i, t) for i in (0, 1) for t in range(1, 14)]
    checked = 0
    worst = F(1000)
    for x, u in paths:
        for y, v in paths:
            if y < x or y < TARGET:
                continue
            # Entire weight interval with interpolated upper reward
            # at least TARGET. A concave cost has its minimum at an end.
            lo = (TARGET-x)/(y-x) if x < TARGET else F(0)
            for z in (lo, F(1)):
                c = budget(u, v, z)
                assert c > 1
                worst = min(worst, c)
                checked += 1

    # Multiple positive paths in the upper integer flow.
    assert 1/(4*F(81, 100)*Q) < TARGET
    assert R+(1-Q)**2/(4*F(81, 100)*(2*Q-R-Q)) < TARGET
    assert ((1-Q-F(1, 4))/(F(9, 10)*(Q-F(1, 4))))**2 < F(1, 500)
    assert Q*cost(F(499, 500))+F(1, 2)*cost(F(499, 1000)) > 1
    print("profiles, end tests, minimum budget floor in millionths:",
          len(paths), checked, worst*10**6 // 1)


def rows(n=5, grid=8):
    def mass(u):
        if 2*u <= grid:
            return 2*u*u
        return grid*grid-2*(grid-u)**2

    count = above = sharp = 0
    for k in range(1, n+1):
        for row in product(range(grid+1), repeat=k):
            arr = (0,)+row+(grid,)
            steps = tuple(zip(arr, arr[1:]))
            den = grid*grid
            f2 = sum((x-y)**2 for x, y in steps) - den
            assert f2 % 2 == 0
            f = max(f2//2, 0)
            d = sum(max(0, x-y) for x, y in steps)
            c = sum(max(0, mass(x)-mass(y)) for x, y in steps)
            u, r = divmod(f, den)
            assert d >= grid*u and (d-grid*u)**2 >= r
            rest = c-den*u
            if 4*r <= den:
                assert rest >= 2*r
            else:
                # rest >= -den+4*grid*sqrt(r)-2*r.
                w = rest+den+2*r
                assert w >= 0 and w*w >= 16*den*r
            count += 1
            above += f > den
            sharp += f > 0 and c == f
    print("rows, weights above one, sharp integer costs:", count, above, sharp)


if __name__ == "__main__":
    certificate()
    rows()
