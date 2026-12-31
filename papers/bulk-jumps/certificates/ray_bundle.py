"""Exact exponent and borderline log checks for RayColumns and RayBundle.

Pairs are powers of m and log(2m). Geometry and the force normalization
are proved in the accompanying texts, not by this audit.
"""
from fractions import Fraction as Q
from itertools import product

s, z, lam, nu = Q(3, 20), Q(1, 200), Q(77, 100), Q(19, 20)
assert 3*(1-lam) < lam < min(Q(4, 5), nu)
assert 1-lam + Q(1, 100) < lam
assert 2*s < Q(1, 3) and 3*s < Q(1, 2)
assert z+2*s < 1-2*s  # disk sum vs the available margin
assert 4*lam > 3  # lateral access, horizontal step count

def check(name, forces, heights, reserve=0):
    terms = [(i+j+1, p+q+reserve)
             for (i, p), (j, q) in product(forces, heights)]
    for term in terms:
        assert term < (0, 0), (name, term)
    print(name, *(str(x) for x in max(terms)))

# Costs are divided by 1/m. Interior box is counted once.
check("core", [(-nu-3*s, -5+3), (-2+4*s, 1-4), (-4, 0)],
      [(Q(2,5), 1)])
def height(t):
    return [(lam-1+4*t, 0), (-Q(1,2)+3*z/2+3*t, 0)]
# At an intermediate scale a=m^(-t), all exponents are affine in t.
# Divide the loss by log powers only in the core computation.
for t in (0, s):
    check("dyadic", [(-nu-3*t, 0), (-2+4*t, 1), (-4, 0)],
          height(t), 1)
check("exterior", [(-nu, 0), (-2, 0)], height(z))
# The two critical equalities when the logarithms are suppressed.
assert nu + 3*s == 2 - 4*s == 1 + Q(2, 5)
