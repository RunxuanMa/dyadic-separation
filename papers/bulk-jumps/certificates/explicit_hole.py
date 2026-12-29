"""Rational verification of all narrow margins in ExplicitHole."""
from fractions import Fraction as F
from math import isqrt


def sqrt_bounds(x):
    scale = 10**13
    lower = isqrt(int(x * scale**2))
    return F(lower, scale), F(lower + 1, scale)


def log_bounds(x):
    # x >= 1, sum 2 * atanh((x-1)/(x+1))
    assert x >= 1
    t = (x - 1) / (x + 1)
    low = 2 * sum(t**(2*i+1) / (2*i+1) for i in range(20))
    return low, low + 2 * t**41 / (41 * (1 - t*t))


def asinh_bounds(x):
    a, b = sqrt_bounds(1 + x*x)
    return log_bounds(x + a)[0], log_bounds(x + b)[1]


r2, R2 = sqrt_bounds(F(2))
r3, R3 = sqrt_bounds(F(3))
pi = F(22, 7)  # upper
r0 = F(".0013")
upper = F(".00164")
ratio = F("1.001")
cc, CC = asinh_bounds(F(1))
assert F(".881") < cc < CC < F(".882")
assert 2 * asinh_bounds(F(1, 2))[0] > F(".96")
assert asinh_bounds(F(2))[0] > F("1.44")
assert pi/2 * r0**2 < upper**2
assert F("4.5") / F(".4")**5 / (1-F(".071")/F(".4")) < 600
error_d = 4 * R2/6 * upper**2 + 600 * upper**4 + 2*pi*r0
assert F("1.7") < 2*cc-error_d and 2*CC+error_d < F("1.8")
assert R2/12 + 200*upper**2 < F(".12")
assert F(".12") / (F(".85") - 8*pi*upper) < F(".15")
assert 1/(1-F(".15")*upper**2) < ratio
assert r2/16 - 200 * upper**2 > F(".087")
assert 8*pi * F(".15") * ratio**4 * upper < F(".007")
assert 2*pi*upper / F(".85") < F(".5")
assert F(".999")*r0 > F(".001455")*R3/2
assert (F(".881") - R2/6 * F(".005") - 100 * F(".005")**2 > F(".877")
        and F(".882") + 100 * F(".005")**2 < F(".885"))
assert F(".89") * (ratio*r0)**2 < F("1.51e-6")
assert pi*r0**2*R2 < F("7.6e-6")
assert F(".885") / F(".877") * F(2, 3) < F(".68")
assert F(".36") > F(".882") * F(".4")
assert (1+1/F("1.4"))/2 < F(".86")
for a, v, c, k, eps, slope in [
        (".05", "1", ".877", ".68", ".023", ".4"),
        (".5", ".04", ".48", ".86", ".112", ".95")]:
    a, v, c, k, eps, slope = map(F, (a, v, c, k, eps, slope))
    assert F("1.51e-6") + F("7.6e-6")*a < c * eps * F(".0001")
    assert 2*k-1+eps <= slope*(1-eps*v)
    assert (1+slope*v)**2 < 1+2*v-v*v
cost = R2 * (1-1/R3) / F(".9996")
assert cost < F(".598")
print("upper transport cost", float(cost), "strict bound 0.598")
w, d, h = 5, F(".47"), F(".545")
L = w+2
Z = 6*L+w
assert F(2*Z, Z+L) == F(94, 54)
assert 2*Z*(1/r3-2*F(".001455")) < Z+L
energy = min(1+h*h, (1-h)**2 * min(5+d*d*(1+w), 6+(1-d)**2))
assert energy > F("1.297")
print("width", F(2*Z, Z+L), "energy", energy, float(energy))
