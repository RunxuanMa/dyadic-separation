"""Rational margins for FreeEdge §§2–3. Does not use floating point."""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run without -O.")


def atan_bounds(x):
    lower = sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(12))
    return lower, lower+x**25/25


def main():
    al, ah = atan_bounds(F(1, 5))
    bl, bh = atan_bounds(F(1, 239))
    pi = F("3.14159")
    s, sh = F("1.73205"), F("1.73206")
    assert pi < 16*al-4*bh < 16*ah-4*bl < F("3.14160")
    assert s*s < 3 < sh*sh
    assert F(5, 6) > 3*sh/(2*pi)
    # Unit-scale uncovered vector density and angular flux.
    assert F(1, 12) < F(1, 2)-3*sh/(4*pi)
    assert F(".598")*(1-F(".06")/pi) > F(".54")
    # Inner error in (7), then minimum on each side of h=alpha.
    a, A, r = s/2, sh/2, 1/s
    g, c, e = F(".23"), F(1, 4), F(".095")
    assert a-c > r and a-r > g*A
    assert (A-pi/4)*r*(1+r)/(pi/4) < e
    constant = -c*c/2-g*A*c+a*c-F(5, 144)
    below = constant-(g*A)**2/2
    above = constant+a*a/2-g*A*A-r*r/2-e
    assert min(below, above) > F(".03")
    print("Chain losses strictly above",
          *(f"{int(100000*x)}/100000" for x in (below, above)))


if __name__ == "__main__":
    main()
