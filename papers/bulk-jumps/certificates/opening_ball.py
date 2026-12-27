"""Constants of the full matched no-jump window. Exact over Q(sqrt(3))."""
from signed import check, s, field

assert __debug__
z = (5+s)/11
L = 1-z
K = 1/(1-2*L)
d = 2-5*L
theta = 11/(4*s)
c11 = 11*s/128
mu2 = theta*(K-1)-2*K
a = field(5)/3
delta = 4*L-1

mu_ref, r = check(11, z,
                  [(".145", "8.24"), (".25", "8.24"), (".355", "8.24"),
                   (z/4, "-8.50"), (field(".5")-z/4, "-8.50")],
                  "7.72", ".005", "-2.91")
m_lo = mu2-field(".5")
m_hi = mu2+field(".5")
assert mu_ref > field("-2.91") > m_hi
assert 2*L > z > L > field(0)
assert 0 < theta*L < 1 and 0 < 3*d < L

ra = -m_lo/(1-theta*L)
wa = 4*(2+L*ra)
rb = (15*theta-m_lo)/(1-theta*(L-3*d))
wb = 4*(2+L*rb+3*(5-d*rb))
assert 2*K < ra < rb < 5/d
for R, W, bound in [(ra, wa, ".181"), (rb, wb, "2.39")]:
    assert R > r and W > 17
    cost = c11*(field(".40")*(R-r)+field(".03")*(W-17))
    assert cost < field(bound)
    print("r <=", R.decimal(), "w <=", W.decimal(), "extra score <=", cost.decimal())

horizontal = 1-a*delta
margin = a*(4-2*theta*delta)-m_hi-theta*L*ra
assert horizontal > field(".08")
assert margin > field(".37")
print("horizontal >=", horizontal.decimal(), "opening margin >=", margin.decimal())
