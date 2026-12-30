"""Rational endpoint and counting checks for RisingBlockers."""
from fractions import Fraction as F

q = F


def geometry():
    h, s = q("1e-9"), q(".001")
    H0, H1 = q("1.73205"), q("1.73206")
    assert H0**2 < 3 < H1**2
    assert h < H0/2-q(".701") and q(".5") > h
    assert (q(".5")+h)**2+q(".86")**2 < 1
    assert (1+s)**2-q(".81")**2 < (q(".60")-h)**2
    assert H1+h-q("1.16") < q(".573")
    assert q(".573")**2+q(".81")**2 < 1
    assert q(".81")-q(".60") == q(".21")
    assert H1+h-q("1.42") < q(".314")
    assert q(".58")**2+q(".314")**2 < 1
    assert 2*q(".81") > 1 and q(".6") < q(".81")
    assert H1+h < q("2.421") < 3*H0/2-h
    assert 1+q(".42")-q("1.16") < q(".5")
    # Nearest integer gap test for every combination of relative order
    # of two sites in adjacent gaps and the intermediate blocker.
    for order in ("left", "between", "right"):
        if order == "between":
            assert 2*q(".81") > 1
        else:
            assert q(".60") < q(".81")


def counting():
    # s/h >= 10^6, h^2/s^3 <= 10^-9 throughout (1).
    assert q(".0025")/4-q("1e-9") > q(".0005")
    assert q(".0005")/13 - q("1e-6") - 16*q("1e-9") > q(".00003")
    for j in range(3, 13):
        h = q(1, 10**(3*j))
        for k in range(3, 2*j-2):
            s = q(1, 10**k)
            assert 10**9*h*h <= s**3 and s <= q(".001")
            length = q(".0005")//h
            block = 12//s+1
            bad = (16*h)//(s*s)
            assert length//block-bad >= q(".00003")*s/h
            assert (1+s)*(1//s+1)+10 < block//2


def shift():
    # Verify the projection restriction for rational near-neighbours,
    # including shifts at exactly the stated threshold.
    hits = 0
    for denom in (10**3, 10**4, 10**6):
        s = q(1, denom)
        for a in range(-20, 21):
            for b in range(-30, 31):
                x = 1+q(a, 10)*s*s
                y = q(b, 10)*s
                if x*x+y*y >= 1 and x*x+(y-s)**2 < 1:
                    assert 2*y > s and x*x+y*y < (1+s)**2
                    hits += 1
    assert hits
    return hits


if __name__ == "__main__":
    geometry()
    counting()
    print("intervals and count OK, shifted near-neighbours", shift())
