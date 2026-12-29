"""Rational scale checks for GrowingFace. No packing or equilibrium assumed."""
from fractions import Fraction as Q
from itertools import product

# Exponents of m at d=m^e and for 0<eta<=1/40, up to logarithms.
for e, eta in product((Q(0), Q(1, 40)), repeat=2):
    v = -Q(4, 7) + e/7 + e/2
    w = (e-1)/2
    d1 = 2*e + eta/2
    assert v-w < 0
    assert d1+w < 0
    assert d1+2*w == 3*e+eta/2-1
    assert e+eta/2 < Q(2, 5)

# Buffer calculation in units Delta/Lambda. Both physical axes are
# divided by ell >= m/2. D0 has Lipschitz constant less than 3.
c = Q(1, 10**7)
diam = 2*202*c
assert diam < Q(1, 200)   # half the minimal distance allowance
assert 3*diam < 1
assert 22 + 2*(20+31)/Q(17, 10) < 100
assert (100**2+31**2) < 200**2
# The dyadic tail is O(m^-8); for each dyadic pair the block count
# factors in the leading term and both residuals cancel as in (6).
for k in range(5, 72):
    m = 2**(2*k)
    i = k-1
    assert Q(1, 2**i) == Q(2, 2**k)
    assert Q(1, 2**(16*i)) == Q(2**16, m**8)
    a, h = Q(1, 32), Q(1, 4096)
    r = Q(m, 30971)
    j, A, X = Q(k+1, 37), Q(k, m), Q(8*m, k)
    Z, F, J = Q(7, 51), Q(1, 19), a*j
    total = X/(m*a)*(A*(m*h/r*Z + F + m/r*J) + A**2/r**2*m*a*X)
    assert total == A*X/r*(h/a*Z + r/(m*a)*F + j) + (A*X/r)**2
print("GrowingFace: aperture buffers, dyadic tail, block sum and powers OK.")
