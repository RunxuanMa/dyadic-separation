"""Rational checks for ReachArea, TiltedArea, NarrowStress and ThinCore.

The pressure comparison, optimality inputs and compactness arguments are analytic.
"""

from fractions import Fraction as Q
from itertools import product


def exponents():
    # m^{-x}=a, m^{-w}=b. Keep logarithmic factors separate.
    # For the short test write w=x+t, 0 <= t <= x-zeta.
    # All losses are affine in x, w, nu and zeta.
    for zeta in (Q(0), Q(1, 50)):
        for x in (zeta, Q(1, 5)-zeta):
            assert 5*x-1 <= -5*zeta
            assert Q(1, 6)-2+7*x <= Q(-13, 30)
            assert -1+4*x <= Q(-1, 5)
        for x in (zeta, Q(1, 6)):
            for w in (x, 2*x-zeta):
                assert w-2*x <= -zeta
                assert 4*x+w-1 <= -zeta
                assert 2*(w+x)-1 <= -2*zeta
                # (6) squared relative to M b a^2, after reserving Z
                assert 5*x+3*w-2 <= -Q(1, 6)-3*zeta
                assert 5*x+3*w-2+zeta/2 < 0
                # Ratio to m^{-nu} b a^2 for an oblique port
                assert Q(1, 6)-2+3*x+4*w <= -4*zeta
    lam = Q(9, 50)
    for nu in (Q(5, 32), Q(1, 6)):
        Z = -nu-3*lam
        eps = -1+2*lam-Z
        assert eps >= Q(9, 160)
        assert -1+4*lam < 0
        assert -1+3*lam+Q(1, 100) < 0
        assert (Z+lam)/2 <= -nu/2-lam
        assert eps/2 >= Q(9, 320)


def accounting():
    for top in range(1, 80):
        h = [1 << j for j in range(top)]
        # One triangle at any depth pays the sum of all lower dyadic tests.
        for cap in h:
            assert sum(k for k in h if k <= cap) < 2*cap
    # Signed combination used for the vertical projection.
    for k, u, v in product(range(1, 8), range(-30, 31), range(-30, 31)):
        q = Q(k, 256)
        a, b = q*u+v, 2*q*u+v
        assert 2*a-b == v and b-a == q*u
        assert v*v <= 5*(a*a+b*b)
        assert q*q*(u*u+v*v) <= 7*(a*a+b*b)
    # Prove the sign of x+y also for the descending step tilted to the right.
    # A unit step with angular error at most .01 has coordinate errors <= .01.
    assert Q(86, 100)**2 < Q(3, 4)
    assert Q(1, 2)-Q(86, 100)+Q(2, 100) < -Q(3, 10)


def integer_pairs():
    checked = 0
    # Rational unit steps on the circle including both signs of normal drift.
    for word in product(range(-3, 4), repeat=4):
        pairs = [(Q(400-j*j, 400+j*j), Q(40*j, 400+j*j)) for j in word]
        assert all(u*u+v*v == 1 for u, v in pairs)
        K = sum(v*v for _, v in pairs)
        if K >= Q(1, 8):
            continue
        for drop, rise in ((0, 0), (1, 0), (0, 1), (1, 1)):
            sub = pairs[drop:len(pairs)-rise]
            dx = sum(u for u, _ in sub)
            assert 0 <= len(sub)-dx <= K
            for step in range(-2, 3):
                slip = dx-len(sub)-Q(step, 2)
                # Two physical endpoint errors at most 1/16.
                if abs(slip) <= Q(1, 8):
                    assert step == 0 and slip <= 0
                    checked += 1
    return checked


if __name__ == "__main__":
    exponents()
    accounting()
    print("pressure exponents and projections OK")
    print("endpoint intervals checked", integer_pairs())
