"""Rational checks for J120-short-edges-zh.md. Run with python3 -S -B."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")

a = F(".866025404")  # upper bound on alpha
al = F(".866025403")
scale = 10**11


def down(x):
    assert isinstance(x, (int, F)) and x >= 0
    return F(isqrt(x.numerator * scale**2 // x.denominator), scale)


def up(x):
    return down(x) + F(1, scale)


def rad(x, y, z):
    return 4*x*y - (x+y-z)**2  # 16 times squared area


def ang(c, b):
    """Prove c <= cos(pi*(1-b)/3) by a lower Taylor polynomial."""
    assert type(c) == type(b) == F and 0 <= b <= 1
    u = F("3.141592654") * (1-b)/3
    h = u*u
    return c <= 1-h/2*(1-h/12*(1-h/30*(1-h/56*(1-h/90))))


def box(v, V, y, Y, z, Z):
    # Paired lower and upper endpoints. Always 1 <= y <= z.
    x, X = 1-V*V, 1-v*v
    z, Y = max(z, y), min(Z, Y)
    if y > Y or z > Z:
        return "empty"
    t, T = x+y-Z, X+Y-z
    A = down(max(0, 4*x*y-max(t*t, T*T)))/4
    B = up(max(0, 4*X*Y-(min(t*t, T*T) if not t <= 0 <= T else 0)))/4
    if A >= a/2+F(1, 8) or B < al/2 or x*y*z > 16*B*B:
        return "area/radius"
    if Z > F("2.41"):
        assert z >= F("2.41")
        if T >= 0:
            return
        m = -T/(2*up(X*Y))
        b = F(".90")
        q = b*m + down(b*(z-b+b*m*m))
        if A + q*down(z)/4 > a+F(1, 8):
            return "opposite"
        return
    H = 2*max(al/2, A)/up(X)
    f = x+2*v*H
    if Z < f:
        return "interior height"
    if V <= F(".004") and Z <= F("1.1"):
        return "small"
    W = A-a/2-(max(Z-2, F(0))+max(Y-2, F(0)))/8
    if T < 0:  # definitely obtuse at the angle opposite z
        W = A-a/2+(max(z-2, F(0))-max(Y-2, F(0)))/8
    if W >= F(".05")*(Y+Z-2) and ang((Y+Z-x)/(2*down(y*z)), 4*W):
        return "angle"
    p = (x+max(z-Y, 0))/(2*up(X))
    if v < F(".1") or Y >= f or p < F(".65") or z < F("1.36"):
        return
    r = 1+v-V*V
    if v > F(".157"):
        r = max(r, 1+2*v*min(F(".94"), H*down(r/Z))-V*V)
    assert 1 <= r <= F("1.6")  # weakened side bound for this box
    Q = down(min(rad(r, 1, z), rad(r, 1, Z)))/4
    if (A+min(Q, F(".45")*down(z)) > a+F(1, 8)
            and A+p*H/2 > 3*a/4+F(1, 8)):
        return "other neighbor"


def bisect(v, V, y, Y, z, Z, d=0):
    what = box(v, V, y, Y, z, Z)
    if what:
        cnt[what] += 1
        return
    assert d < 95, (v, V, y, Y, z, Z)
    args = [v, V, y, Y, z, Z]
    k = max((4, 2, 0), key=lambda i: args[i+1]-args[i])
    for i in (k, k+1):
        new = args.copy()
        new[i] = (args[k]+args[k+1])/2
        bisect(*new, d+1)


def constants():
    assert al**2 < F(".75") < a**2
    L = F("9.519696")
    E = 4*L*L - 418*al
    assert E < F(".5") and (E/4+2*F(".00519"))/al < F(".157")
    assert F(".314")**2 < F(".099") and 1-F(".099") > F(".949")**2
    assert F(".5")-al < -F("1.6")*F(".099")
    # Opposite face of a hypothetical negative area excess.
    assert a/F(".949") < F(".913") and 1-F(".913")**2 > F(".407")**2
    assert 1+F(".90")+2*F(".949")*F(".407") > F("2.67")
    m, b = F(".407"), F(".90")
    q = b*m + down(b*(F("2.67")-b+b*m*m))
    assert q*down(F("2.67"))/4-a/2 > F(".125")+F(".40")*F(".099")
    # A right triangle at a corner, and the other triangle on its hypotenuse.
    P = 1-F(".52")*F(".157")**2
    assert P > F(".987")
    assert b+(a+F(".25"))**2/b < F("2.30")
    assert P/2+down(rad(1, 1, F("2.12")))/4 > a+F(".125")
    assert (down(b*(F("2.12")-b))/2+down(rad(1, 1, F("2.30")))/4
            > a+F(".125"))
    assert F("2.41")-((a+F(".25"))/F(".949"))**2 > 1
    assert 1+F(".90")+F(".949") > F("2.41")
    # A perpendicular wall when the short edge is in the angular test.
    assert 2*F(".1")*(F(".949")-F(".5")) > F(".214")**2
    assert 2*F(".157")*(F(".949")+F(".157")-F(".94")) > F(".157")**2
    assert F("1.36")+b+2*F(".949")*F(".65") > 4*(1-F(".65")**2/F("2.41"))
    assert down(F("1.36"))+down(1-F(".90")**2) > F("1.8")*a
    # Nonobtuse, clean triangles. Piecewise concavity within the unit boxes.
    for x, y, z in combinations_with_replacement(range(1, 5), 3):
        if z <= x+y:
            s = F(sum(t >= 3 for t in (x, y, z)), 8)
            rhs = a/2+s+F(".035")*(x+y+z-3)
            if z > 1:
                assert rad(x, y, z) > 16*rhs**2
    # Bound for the middle angle over the last range of z.
    for i in range(1940, 2410):
        z, Z = F(i, 1000), F(i+1, 1000)
        ct = max(up(Z)/2, (Z-F(".10"))/(2*down(b*z)))
        assert ang(ct, F(".28")*(z-1))
    # Horizontal rows, trace threshold and pointwise offsets.
    assert a*F("16.6")**2/418 < 1
    d = 2*L-19
    f = down(rad(1, 1, (1+d)**2))/4-a/2
    assert 0 < d < F(".04") and f > F(".01099")
    assert up(rad(1, 1, (1+d)**2))/4-al/2 < F(".012")
    assert E-44*f < F(".0163")
    assert E < F(".25")+36*f-4*F(".099")*F(".2")
    assert F("1.19") < F(".8")*down(4-F("1.19")**2)
    assert F(".163")/4 < F(".079")*(1-2*F(".082")-F(".314"))
    assert L**2*(1-F(".0000002")) > F(209**2, 482)


constants()
cnt = Counter()
for z, Z in [("1", "2.41"), ("2.41", "4")]:
    bisect(*map(F, ["0", ".314", 1, Z, z, Z]))
print("short edges, exact interval leaves", sum(cnt.values()), dict(cnt))
