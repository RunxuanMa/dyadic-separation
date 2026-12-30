"""Rational arithmetic checks for outward forces and boundary fans at n=120."""
from math import isqrt, factorial
from fractions import Fraction as Q

# pi bracket from Machin
def arctan(n):
    v = sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(14))
    return v, v+Q(1, 29*n**29)


def trig(degrees, cosine=False):
    x = Q(degrees)*pi/180
    assert 0 <= x <= 1
    j = int(not cosine)
    v = sum((-1)**i*x**(2*i+j)/factorial(2*i+j) for i in range(9))
    # Also cover replacing pi in the angle by its lower bound
    a = 10**12
    return Q(v*a//1-3, a), Q(v*a//1+3, a)


def boundary(x, a, b, tau, cap):
    # Side, coordinates in millionths. Sum along each edge, times
    # its normal distance from p. Degree-zero homogeneity divides by 2.
    U, N = 10**6, 8192
    B = 10643434
    y = 640000
    D = (x+U//2, y+U//2, B-x-U//2, B-y-U//2)
    assert a*a+b*b <= 10**8
    ans = 0
    for i, d in enumerate(D):
        r = (d if i >= 2 else -d)*N
        val = 4*U
        for j in range(N):
            s = B*j-D[1-i%2]*N
            u, v = (r, s) if i%2 == 0 else (s, r)
            num = (a*u-b*v)*100
            den = isqrt(u*u+v*v)+(num < 0)
            val += max(0, tau-(-num//den))
        ans += d*val
    integral = Q(ans*B, 2*U**3*N)
    assert integral < cap*Q(866025, 10**6)
    return integral


def average():
    assert 1732050**2 < 3*10**12 < 1732051**2
    assert Q(906, 1000) < pi*10**6/(2*1732051)
    assert (pi+Q(1, 10**15))*10**6/(2*1732050) < Q(907, 1000)
    assert 1732050*577351 > 10**12
    assert Q(907, 1000)*Q(537, 1000)/8 < Q(61, 1000)
    # The bound .057 uses pi/(4 alpha) > .9066
    assert pi*10**6/(2*1732051) > Q(9066, 10000)
    assert Q(934, 10000)*Q(61, 100) < Q(57, 1000)
    assert (1-Q(537, 4000))**2 < Q(3, 4)
    assert (1-Q(61, 100)**2/2)**2 < Q(2, 3)
    tot = Q(0)
    for k in range(1, 120):
        r1 = isqrt((k+1)*10**12)//2-500000
        r2 = isqrt((k+1)*866025*10**13//31415927)-577351
        r = Q(max(10**6, r1, r2), 10**6)
        tot += Q(61, 1000)/r**2+Q(57, 1000)/r
    assert tot < Q(395, 100)
    assert 6244**2 * 25**2 > 7811**2*(32**2-25**2)
    assert 781250*32 == 25000000
    # Severe corner force and shallow-site oblique force
    print('integral bounds', boundary(0, 0, 10000, 1000000, 70),
          boundary(781250, 6244, 7811, 820000, Q(943, 10)))
    assert Q(943, 10)+Q(395, 100) < Q(82, 100)*Q(119906, 1000)


def fans():
    def s(x):
        return trig(Q(str(x)))[0]
    def S(x):
        return trig(Q(str(x)))[1]
    def c(x):
        return trig(Q(str(x)), True)[0]
    def C(x):
        return trig(Q(str(x)), True)[1]
    assert c(36) > Q(809, 1000)
    assert 2*S(36) < Q(1176, 1000)
    assert S(36)/c(36) < Q(727, 1000)
    assert 7*1176+2*619 < 9490 and 12*809000 > 9643434
    t = Q(727, 1000)
    assert 3*s(13.7) > t*C(13.7)
    assert 2*s(26.4)-S(9.6) > t*C(9.6)
    assert 2*s(29) > t+S(13.7)
    assert 2*s(16.3) > t-S(9.6)
    assert 5*s(9.6) > t


a, b = arctan(5)
c, d = arctan(239)
pi = Q(3141592653589793, 10**15)
assert pi < 16*a-4*d < 16*b-4*c < pi+Q(1, 10**15)
if not __debug__:
    raise RuntimeError('Assertions are necessary.')
if __name__ == '__main__':
    average()
    fans()
    print('outward and arch inequalities checked')
