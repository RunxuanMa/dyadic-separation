"""Exact rational checks of the short-chain constants, plus small staircase tests.

Run with Python 3, without -O. No external packages are needed.
"""
from fractions import Fraction as Q
from itertools import product

D = 4096
M = 10**8
zeta = Q(1, 4*M)
delta = zeta*zeta/8
eta0 = Q(1, 10000)
tau_max = Q(1, 10**19)
eps = Q(1, 10**23)


def check_constants():
    # For paths with G <= eta0, 1 - 5G <= a <= 1 + 5G.
    # Also sum b^2 <= 2 sum kappa + 2 sum (1-a)_+ <= 12 G.
    amin = 1 - 5*eta0
    assert amin > Q(99, 100)
    assert (10*eta0)**2 + 4*12*eta0 < 1  # two potential next points
    assert 2*(1+5*eta0) + 2*3 < 12
    assert Q(1, M-1) > 2*zeta
    assert Q(2*48*D, M) < Q(1, 200)
    # Chain outside the selected class.  Write u = sqrt(G)/tau >= 64.
    # b_+/a <= 4 sqrt(G).  The quadratic below is increasing for u>=64.
    assert 12 < 16*amin**2
    u = 64
    assert u*u == D
    assert (1-eps)*u**2 - 8*(1+eps)*u - delta > 0
    assert 2*(1-eps)*u - 8*(1+eps) > 0
    # Selected chain.  For a the crossing component,
    # G/tau^2 >= (b/tau)^2/(2a) - (5D tau)^2/(2 amin).
    # Complete the square with the exact coefficient 1/a.  Bound
    # the discarded terms even if every relative o(1) is as large as eps.
    assert D * tau_max**2 < eta0
    assert 12*D <= 222**2
    upper = (delta - zeta**2/(2*(1+5*eta0))
             + (5*D*tau_max)**2/(2*amin) + eps*(D+Q(2*222, 1)/amin))
    assert upper < -zeta**2/4
    print("D =", D, "amplitudes =", M, "delta =", delta)
    print("selected normalized remainder <", -zeta**2/4)


def check_staircases():
    # Exhaust small adversarial patterns.  d is the extra index
    # (i - initial - j)/2, so a row's veto set can be reused at both parities.
    count = 0
    for rows in product(range(8), repeat=4):
        for parity in [0, 1]:
            old, budget = None, 0
            for j, mask in enumerate(rows):
                i = parity if old is None else old + 1
                budget += mask.bit_count()
                while (mask >> ((i - parity - j)//2)) & 1:
                    i += 2
                assert i <= parity + j + 2*budget
                assert i % 2 == (parity+j) % 2
                if old is not None:
                    for x in range(old-6, old+11, 2):
                        for h in [-1, 1]:
                            assert not (x <= old and x+h > i)
                old = i
            count += 1
    print("staircases checked =", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks.")
    check_constants()
    check_staircases()
