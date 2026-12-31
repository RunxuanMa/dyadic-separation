"""Endpoint checks for InsideCuts and the force errors in SideSag."""
from fractions import Fraction as F

k, t, beta = F(508,1000), F(81,1000), F(55,1000)
kap, d = F(1,10**6), F(889,1000)
tests = []
for z in [F(127,1000), F(136,1000)]:
    assert 7*z < 1 and 6*z+2*kap < 1 and 5*z < 1
    assert 2*z+kap < (1-t)/2
    assert -1+3*z < -F(4,7)
    assert -1+4*z+(1+t)/2-1+z <= -F(4,7)
    assert d-3*z <= k
    vals = (-1+4*z-beta+k, -1+7*z-beta, -F(4,7)+k,
            -1+3*z+t+k,-1-2*z+k,-2+9*z+(1+t)/2-beta,
            -1+3*z+k,-F(4,3)+16*z/3+k,
            -F(8,9)+8*z/9+5*(1-t)/18+k)
    tests.extend(vals)
assert max(tests)==-F(3,1000)
assert k-F(4,7)<-F(63,1000)
assert d-3*F(136,1000)==F(481,1000)
print(len(tests),'affine tests passed; largest exponent',max(tests))

# Lateral measurement uses z smaller than the innermost exponent.
low = (d-F(1,2))/3
for z in [low, F(135,1000)]:
    assert z < F(136,1000)
    assert d-(1-z)/2 < F(1,2)
    assert k-z < F(1,2)
    assert k-1+5*z < F(1,2)
    assert 4*z-beta < F(1,2)
    assert -1+6*z < 0
    assert -F(4,7)+2*z+kap < 0
    assert 1-2*z > F(1,2)
    assert F(1,2)-2*z>0
print('lateral thresholds verified; critical mass exponent', F(1,2)-4*low)
