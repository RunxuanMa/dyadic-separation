"""Exact finite checks for OpenRows, FlatCuts and ForcedFlow.

Discrete turn distributions, rows with interrupted contacts, and exponents.
No sampling of global optimizers and no transference from limit jumps.
"""

from fractions import Fraction as Q
from itertools import product


def turns():
    """Twice horizontal travel, with the safe direction to the right.

    For each pair of leg counts check extreme possible turns. Intermediate
    locations are affine in each integer parameter. For a sum of two independent
    uniform counts use the largest atom of either marginal as an upper bound.
    """
    checked = 0
    for h in range(1, 1001):
        for r in range(h + 1):
            ell = h - r
            if h < 100:
                paths = [(r, -ell)]
                div = 1
            elif 5 * max(r, ell) >= 4 * h:
                a = max(r, ell)
                lo, hi = (2*a + 4)//5, 3*a//5
                div = hi - lo + 1
                if r >= ell:
                    paths = [(t, -ell, r-t) for t in (lo, hi)]
                else:
                    paths = [(-t, r, t-ell) for t in (lo, hi)]
            else:
                lo, hi = (h + 24)//25, h//15
                div = hi - lo + 1
                paths = [(r-k, -t, k, t-ell)
                         for k, t in product((lo, hi), repeat=2)]
            assert div >= 1 and 300*div >= 3*h
            for legs in paths:
                x = 0
                assert sum(map(abs, legs)) == h
                for j in legs:
                    x += j
                    assert min(0, r-ell) <= x <= h
                assert x == r-ell
            checked += 1
    return checked


def port_signs():
    """If the two inner endpoints have positive net increment, a contact
    must be missing. Unbalanced forces on any subinterval are tested by TV.
    """
    checked = opened = 0
    clipped = lambda t: min(1, max(-1, t))
    for d in product((-2, 0, 1, 2), repeat=4):
        for q in product((0, 1, 3), repeat=6):
            if any(q[i+1] and x > 0 for i, x in enumerate(d)):
                continue
            tv = sum(abs(y-x) for x, y in zip(q, q[1:]))
            delta = sum(d)
            if delta > 0:
                assert min(q[1:-1]) == 0 and max(q) <= tv
                opened += 1
            for left in (-3, 0, 1, 5):
                outer = left + 1  # a left horizontal contact never rises in u
                outside = q[-1]*clipped(left+delta) - q[0]*clipped(outer)
                change = (q[-1]-q[0])*clipped(left)
                bound = tv*min(2, max(0, delta))
                assert outside <= change + bound
            checked += 1
    return checked, opened


def exponents():
    # Quantities are exponents of m on the log scale. z is -log_m r.
    nu, lam, eta, stop = map(Q, ('.165', '.01', '.001', '.335'))
    budget = nu-lam
    assert Q(5, 32) < nu < Q(1, 6)
    assert 1-nu-Q(5, 2)*stop == -Q(1, 400)
    terms = []
    # Offset exponent p = -log_m a between z/2 and 2z/3.
    # b = c0 min(a,m^lambda r^2/a^2). Cut the triangle by the switch line.
    for z in (eta, 2*lam, stop):
        for p in {z/2, 2*z/3, max(z/2, (2*z-lam)/3)}:
            assert z/2 <= p <= 2*z/3
            t = max(p, 2*z-2*p-lam)
            target = -budget - 2*z
            assert -nu-t-2*p <= target
            assert 1-t-2*p > Q(1, 10)
            assert 1-t-3*p > 0
            assert t-2*p < 0
            mult = max(0, eta-1+t+4*p)
            assert mult-2+2*t < 0
            high = mult-2+p+3*t-target
            assert high < 0
            low = -2+3*t+5*p+max(0, -1+2*(p+t))
            assert low < -Q(1, 8)
            terms.append(high)
        for h in (z, 4*z/3):
            # log_m H = -h, log_m w = -w, ignoring logarithms.
            w = z-Q(9, 10)*(h-z)
            mult = max(0, eta-1+w+2*h)
            assert 1-w-h > Q(1, 10)
            assert mult - 2 + 2*w < 0
            up = mult-2+2*w+h+budget+2*z
            assert up < 0
            terms.append(up)
        assert -budget + Q('.14') + eta <= -Q('.014')
        # Sum versus geometric mean estimates in ForcedFlow (8).
        e1 = -budget-Q('.14')+z
        e2 = -budget+(1-Q('.14'))/2-z
        assert (e1+e2)/2 == -Q('.010')
    return max(terms)


if __name__ == "__main__":
    print("leg-count pairs:", turns())
    print("row-flow pairs and positive increments:", port_signs())
    print("largest relative curvature exponent:", exponents())
