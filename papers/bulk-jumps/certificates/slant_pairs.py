"""SlantPairs exact power bookkeeping, including the logarithmic endpoint."""
from fractions import Fraction as Q
from itertools import product

class Cost(tuple):
    def __new__(cls, m, log=0):
        return super().__new__(cls, (Q(m), Q(log)))
    def __mul__(self, other):
        return Cost(self[0] + other[0], self[1] + other[1])
    def __pow__(self, n):
        return Cost(self[0]*n, self[1]*n)
    def __str__(self):
        return f"m^{self[0]} L^{self[1]}"

g = Cost(-1)
m = Cost(1)
L = Cost(0, 1)
W = Cost(Q(3,4), 2)
M = Cost(-Q(3,4), -3)
Z = max(M, g**2)
Z0 = max(M * m**(-Q(1,2)), L * m**(-Q(4,3)))
assert m**Q(3,4) * L < W
assert (m * W**-1)**3 < W
assert W * Z < Cost(0)
assert W * g * Z < g and W * g * M < g
assert L * Z0 < g
print("body and clean layers", W * g * Z)
print("local cut", Z0)

bad = max(L**2 * Z0, L**Q(3,2) * (Z * Z0)**Q(1,2))
print("paired layers", bad)
assert bad < g

def sizes(t):
    a = Cost(-t)
    B = Cost(Q(1,200)) * a**-2
    A = g * a**-4
    assert B < m * a**2
    return [Cost(Q(1,2), Q(3,2)) * A, B * (g * B)**Q(1,2)]

# All intermediate exponents are affine functions of t.
for t in (Q(0), Q(1,6)):
    a = Cost(-t)
    costs = [M*a**3, L*g**2*a**-4, g**4]
    total = max(z*h*L for z,h in product(costs, sizes(t)))
    print("remaining ports, t =", t, total)
    assert total < g
outer = Z * max(sizes(Q(1,200)))
print("outside", outer)
assert outer < g

# Check the normal-flow projection factors of the one-step identities.
for denominator in range(1, 201):
    for numerator in range(1, denominator+1):
        a = Q(numerator, denominator)
        assert (1-a*a)/a >= 2*(1-a)
        assert a >= Q(3,4) or 1-a >= Q(1,4)
