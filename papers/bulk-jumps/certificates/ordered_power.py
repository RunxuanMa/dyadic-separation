"""Exact checks for the losses and ordered allocation in OrderedPower."""
from fractions import Fraction as Q
from itertools import product

d, eta = Q(889,1000), Q(1,10000)
assert min(Q(53,57)-d, Q(7,171), Q(55,1000))-Q(1,1000) > Q(39,1000)
assert Q(4,7)-Q(508,1000) > Q(63,1000)
assert -Q(4,7)-3*Q(127,1000)+d < -eta
assert d-Q(90,100) < -eta
assert Q(1,4000)-Q(3,10**6) > eta

tests = 0
for n in range(1,6):
    for r in product(range(3), repeat=n):
        for c0 in product(range(3), repeat=n-1):
            c = c0+(0,)
            err = max(sum(r[u:v])-sum(c[u:v-1])
                      for v in range(1,n+1) for u in range(v))
            d = 0
            for i in range(n):
                s = min(c[i],d+r[i])
                d += r[i]-s
                assert d == max(sum(r[u:i+1])-sum(c[u:i+1])
                                for u in range(i+2))
                assert 0 <= d <= err
            tests += 1
print('PASS: exponent margins and',tests,'ordered allocations')
