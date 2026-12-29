"""Rational checks for SevenSites.md, with all lengths in separation units."""
from fractions import Fraction as F
from math import isqrt


def down(x):
    d = 10**9
    a = isqrt(x*d*d//1)
    assert a*a <= x*d*d < (a+1)**2
    return F(a, d)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    alpha = F(".866025")
    upper = F(".866026")
    assert alpha**2 < F(3, 4) < upper**2
    h = F("1.2")
    for m, y in ((4, F(".65")), (6, F(".751"))):
        assert y + m*(down(1-y*y/3)-y)/2 > h
    assert y + 5*(alpha*down(1-y*y)-y/2) > h
    for s, margin, vertical in ((F(".449"), F(".0579"), F(".335")),
                                (F(".249"), F(".268"), F(".68"))):
        c = down(1-s*s)
        assert c > F(".893")
        assert c/2-upper*s > margin
        assert (1-margin)**2+vertical**2 < 1
    # cos(60 - arcsin s) increases on this interval.
    for s, bound in ((F(".449"), F(".837")), (F(".15"), F(".63")),
                     (F(".24"), F(".71"))):
        assert (bound-upper*s)**2 > (1-s*s)/4 and bound > upper*s
    assert h-alpha < F(".334") and 1-alpha < F(".134")
    assert F(".942")**2+F(".334")**2 < 1
    assert F(".99")**2+F(".134")**2 < 1
    assert F(".76")**2+F(".65")**2 > 1
    assert F(".936")**2+F(".35")**2 < 1
    # 6 tan(7.5 degrees) < 6 tan(15 degrees) < sqrt(3).
    assert 6*(2-2*alpha) < 2*alpha
    assert h-F(".15")/2-alpha*down(1-F(".15")**2) < F(".27")
    assert F(".27")**2+F(".962")**2 < 1
    assert F(".96")**2+F(".28")**2 == 1
    for m in range(1, 7):
        assert m+F(".337") < (m+1)*F(".942")
        assert m*F(".134") < 2*alpha
        if m <= 5:
            assert m+max(F(".837")-F(".28"), F(".63")) < (m+1)*F(".942")
            assert m+F(".71") < (m+1)*F(".962")
    print("seven-site bound: all rational margins verified")


if __name__ == "__main__":
    main()
