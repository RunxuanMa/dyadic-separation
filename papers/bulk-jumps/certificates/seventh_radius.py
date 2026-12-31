"""Rational bounds for the original (zeroth) hole at the 7-wave price."""
from fractions import Fraction as F
from math import isqrt


def sqrt_bounds(x):
    lower = isqrt(int(x*10**44))
    return F(lower, 10**22), F(lower+1, 10**22)


r2, R2 = sqrt_bounds(F(2))
r3, R3 = sqrt_bounds(F(3))
p = F(22, 7)
r, t = F(".0026"), F(".00327")
assert p/2 * r*r < t*t
assert 4*R2/6*t*t + 600*t**4+2*p*r < F(".036")
assert R2/12+200*t*t < F(".121")
assert F(".121")/(F(".85")-8*p*t)<F(".16")
assert 1/(1-F(".16")*t*t)<F("1.001")
assert r2/16-200*t*t > F(".086")
assert 8*p*F(".16")*F("1.001")**4*t<F(".014")
assert 2*p*t < F(".85")/2
assert F(".89")*(F("1.001")*r)**2<F("6.04e-6")
assert p*r*r*R2 < F("3.01e-5")
assert p*r < F(".009")

x0=F(".0108")
z0=4*x0*x0
assert R2*(1-1/R3)/(1-z0) < F(".597996")
assert F("6.04e-6")/x0**2 < F(".052")
assert F("6.04e-6")+F("3.01e-5")*F(".05")<F(".877")*F(".075")*x0**2
a=F(".68")
assert F(".885")*F(2,3) < a*F(".868")
assert F(".885")*(a+a**3/3)/(1+a*a) < a*(F(".868")-F(".052"))
assert F(".36")+F(".075") < F(".5")
assert F(".36")+F(".075")/4/F(".925") < F(".39")
assert (1+F(".5")*F(".75"))**2 < 1+2*F(".75")-F(".75")**2
assert 1+F(".39") < r2

s=F(".8")
assert 1/F("1.4")+1 < 2*F(".86")
assert F(".36")/F(".882") > F(".4")
assert s*(1+1/(1+F(".4")*s*s))/2 < F(".72")
assert (1+1/F("1.4"))/2-F(".06")*s**3/F("1.764") < F(".841")
assert F(".36")*s*s+F(".48")> F(".71")
vmax=x0*x0/F(".05")**2
assert vmax<F(".047")
for c,k,eps in [(F(".48"),F(".72"),F(".38")),
                 (F(".71"),F(".841"),F(".256"))]:
    assert F("6.04e-6")+F("3.01e-5")/2<c*eps*x0*x0
    assert 2*k-1+eps < F(".95")*(1-eps*vmax)
assert (1+F(".95")*vmax)**2 < 1+2*vmax-vmax*vmax
print("cost upper bound", float(R2*(1-1/R3)/(1-z0)))

a,b=sqrt_bounds(F(13))
lo,hi=1/(2*R3)-F(2,7),1/(2*r3)-F(2,7)
h0,h1=(7-b)/6,(7-a)/6
assert F(".00296")<lo<hi<F(".002961")
assert F(".999")*r>F(".00299")*R3/2
assert F("1.32006339")<1+h0**2<1+h1**2<F("1.32006340")
print("R and E",float(lo),float(1+h0**2))

# Uniform reaction test on a right neighborhood of R_7
eps=F(1,10**10)
assert lo* r3/2 * F(".999")/F("1.001") > F(".00255")
tau=F(".072")*F(".00255")**3/(F("1.8")*F("1.01")*(R3/2))
assert tau>F("7e-10")
def ratio(h): return (1+h*h)/(1-h+h*h)
assert (1-2*tau)/(2*(F(2,7)-eps)) < ratio(h0-eps)
assert 1+(h1-eps)**2 < 1+h0**2-F("1e-10")
assert 1/(2*(F(2,7)-eps))<ratio(h0+F("1e-8"))
assert 1+(h1+F("1e-8"))**2<F("1.321")
print("R-2D lower bound", float(tau))
