"""Rational endpoint checks for the thin high groups in ShallowPower."""
from fractions import Fraction as F

k, w, y = map(F, ('.508', '.136', '.890'))
kap = F(1, 10**6)
assert w < F(1, 7)
assert F('.889')-w-F('.300') == F('.453')
assert F('.453') < F(1, 2) and k-F(4, 7) < -F('.06')
assert y-F(4, 7)-F(1, 2) < 0
bounds = []
for v in (F('.272'),F('.300')):
    assert 3*v+2*kap < 1 and 2*v < 1-w
    assert v>w and 2*v>w and -2+v+kap < -2+4*v
    assert -1+4*v+2*kap < v
    assert F('.889')-v-w<=k
    direct = [k-F(4,7), -1+3*v/2+k, -F(8,9)+v+k, v+w-1+k,
              -F(4,3)+8*v/3+k, max(-F(4,7),v+w-1)+k, -1-v+k]
    first = -2+(1-v)+y-1+3*v+k
    second = -2+(1-v)+y+2*(-1+2*v)+2-(1-w)
    assert first == -F('.602')+2*v and second == -F('.974')+3*v
    assert second <= -F('.074')
    bounds.extend(direct+[first/2,second/2])
assert max(bounds)==-F('.001')
assert max(bounds)+3*kap < -F('.0005')
print(len(bounds),'bounds, largest exponent before logs and disk allowance',max(bounds))
