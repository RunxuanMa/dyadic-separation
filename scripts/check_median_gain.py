"""Verify numerical bounds in MedianGain, Nonagon and MedianRectangles."""
from fractions import Fraction as F


def check():
    # h = 1/(2 sin(20 deg)). Use the monotonicity of sin(3 arcsin x)
    # for 0 < x < 1/2, and sin(60 deg)^2 = 3/4.
    lo, hi = F("1.7320"), F("1.7321")
    assert lo**2 < 3 < hi**2
    h0, h1 = F("1.46"), F("1.46191")

    def triple(x):
        assert 0 < x < F(1, 2)
        return 3*x-4*x**3

    assert triple(1/(2*h1))**2 < F(3, 4) < triple(1/(2*h0))**2
    # cos(36 deg) = (1+sqrt(5))/4 > 0.809.
    assert (4*F("0.809")-1)**2 < 5
    assert (3-2*h0)**2 + 2*(3-h0)**2*(1-F("0.809")) < 1
    # No angular gap of 60 deg, using h*(2-h) decreasing above 1.
    assert 4-(2+hi)*h0*(2-h0) > 1
    assert h0*lo/2 > 1 and h1 < 2
    # Two nearby points on the first site's circle.
    d, D, v = F("0.5315"), F("0.6"), F("0.081")
    c, u = F("0.99672"), F("0.9081")
    assert F("0.99")**2 < 1-v*v < c*c
    assert 1-(F(1, 2)-v)**2 < u*u
    assert v < (F("0.99")-D)*(F(1, 2)-v)
    assert 2*D < min(2*c, c+u)
    bound = F("2.4198")
    assert max(d*d+h1*h1, D*D+(2-D)**2, d*d+(2*c-d)**2,
               d*d+(c-d+u)**2 + F(1, 4)) < bound
    assert F(3, 2)+(1+1/lo)**2 < bound+F(9, 4) == F("4.6698")
    assert bound < 2*F("1.10")**2 == F("2.42")
    print("Median bounds checked with fractions: d2 <= 1.46191, B2 = 2.4198, B3 = 4.6698.")


def check_rectangles():
    # Rational margins in Sections 3-4 of MedianRectangles.md.
    r0, r1 = F("0.707106"), F("0.707107")
    assert r0*r0 < F(1, 2) < r1*r1
    i0, i1, i2 = F("0.8619"), F("0.4714"), F("0.3097")
    assert F(4, 3)*(1-r1/2) > i0
    assert F(2, 3)*r0 > i1
    assert 4*(1-r0)-i0 < i2
    q0, q1, c0 = F("0.577"), F("0.578"), F("0.192")
    assert 3*q0*q0 < 1 < 3*q1*q1 and c0 < q0/3
    J = F("1.358")
    assert 3*i1 > 2*q1*i2
    assert i0+q0*i1+c0*(3*i1-2*q1*i2)+c0/9 > J
    # Enclose pi by the alternating series in Machin's identity.
    def atan_bounds(x):
        lo = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(8))
        return lo, lo+x**17/17

    a, b = atan_bounds(F(1, 5))
    c, d = atan_bounds(F(1, 239))
    pi0, pi1 = F("3.14159"), F(22, 7)
    assert pi0 < 16*a-4*d < 16*b-4*c < pi1
    alpha0, alpha1 = F("0.866"), F("0.867")
    assert alpha0**2 < F(3, 4) < alpha1**2
    assert (16-4*pi0)/(3*alpha0) < F("1.322")
    assert (alpha0/pi1)**3 > F("0.144")**2
    assert (J-F("1.322"))*F("0.144") > F(1, 200)
    assert pi0/(200*alpha1) > F("0.018")
    print("Rectangle margins checked: J > 1.358 and saving coefficient > 1/200.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
    check_rectangles()
