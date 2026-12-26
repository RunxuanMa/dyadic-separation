"""Rational checks for SurfaceExchange.md and RotationBudget.md.

Verify numerical inequalities in the analytic proofs and test the staggered
row construction at specified side lengths. No optimization or Lean here.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

GRID = 10**24


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        assert self.lo <= self.hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, y):
        y = bounds(y)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-bounds(y))

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = bounds(y)
        vals = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = bounds(y)
        assert y.lo > 0
        return self * Interval(1/y.hi, 1/y.lo)

    def __rtruediv__(self, y):
        return bounds(y) / self


def bounds(x):
    if isinstance(x, Interval):
        return x
    assert isinstance(x, (int, F, str))
    return Interval(F(x), F(x))


def root(x):
    x = bounds(x)
    assert x.lo >= 0
    low = isqrt((x.lo * GRID**2) // 1)
    high = isqrt((x.hi * GRID**2) // 1) + 1
    return Interval(F(low, GRID), F(high, GRID))


def log_positive(x):
    """Positive atanh series with a geometric tail for x >= 1."""
    def at_endpoint(v):
        z = (v-1)/(v+1)
        assert 0 <= z < 1
        terms = 64
        partial = sum(2*z**(2*j+1)/(2*j+1) for j in range(terms))
        k = 2*terms + 1
        error = 2*z**k/(k*(1-z*z))
        return (partial * GRID) // 1, ((partial+error) * GRID) // 1 + 1

    return Interval(F(at_endpoint(x.lo)[0], GRID),
                    F(at_endpoint(x.hi)[1], GRID))


def atan_reciprocal(k):
    z = F(1, k)
    m = 20
    partial = sum((-1)**j * z**(2*j+1)/(2*j+1) for j in range(m))
    return Interval(partial, partial + z**(2*m+1)/(2*m+1))


def check(name, x, low, high):
    assert F(low) < x.lo <= x.hi < F(high), name
    print(f"{name:30} {low} < value < {high}")


def constants():
    pi = 16*atan_reciprocal(5) - 4*atan_reciprocal(239)
    alpha = root(3)/2
    factor = root(alpha)
    R = 1/root(3)
    one = log_positive(1 + root(2))
    two = log_positive(2 + root(5))
    half = log_positive((1 + root(5))/2)
    U = (root(2)+one)/6
    D = (2+root(2)+5*one)/15
    mid = ((5*root(5)+1)/8+two/2+half)/6-U
    wall = 5*D/4-U
    lower = wall+(wall-mid)/(2*alpha)-mid
    upper = 2*wall
    gap = factor*(upper-lower)
    cut = mid/factor
    p = 2*(D-U)
    q = p-2*mid
    delta = p-2*q
    check("midline", mid, ".07166414986", ".07166414987")
    check("wall", wall, ".26915893322", ".26915893323")
    check("p0", p, ".277615149865", ".277615149866")
    check("q0", q, ".134286850133", ".134286850134")
    check("gap", gap, ".211060639272", ".211060639273")
    check("one strip", cut, ".077008140635", ".077008140636")
    assert (U-(D-U)).lo > 0
    assert (wall+wall/(2*alpha)).hi < F(1, 2) < (2*wall).lo
    assert (4*q-p).lo > 0

    # One wall. cos(2 arccos(5/8)) < cos(pi/2 + asin(1/10)).
    assert 2*F(5, 8)**2-1 < -F(1, 10)
    assert (root(1-F(5, 8)**2)*F(2, 3)).lo > F(1, 2)
    assert (pi/8+pi/40-alpha/2-F(1, 30)).lo > 0
    assert (pi/4-alpha/2-R/3).lo > 0
    assert (pi/4-F(1, 10)-F(1, 3)).lo > 0
    assert (1/(12*root(F(99, 100)))).hi < F(1, 10)
    cap = (pi/3-alpha)/6
    assert (cap/(2*(2*R-1))).lo > F(97, 1000) > F(1, 18)
    assert (R/(1+root(F(2, 3)))).hi < F(32, 100)
    assert (alpha*F(32, 100)).hi < F(1, 3)

    # Center disk and annulus at scale sqrt(t).
    assert (alpha*(upper-lower)).hi < F(197, 1000)
    b = F(11, 50)
    c = pi*(F(1, 4)-b/6)
    C = root(3*pi/2)/2
    K = 2*pi*(1+2*R)*C
    check("mass outside disk", (F(197, 1000)/b**2+2*K*b)/c, "15.72", "15.73")
    assert (20*factor-16).lo > F("2.61") > F("2.2") > (1+2*R).hi
    assert (22*factor-18-4*R).lo > F(".16")

    # Three consecutive half-integer widths and the rotation estimates.
    assert (2/root(3)-1).lo > 0
    assert (3/root(3)-2).hi < 0
    H3 = 3/(2*factor)
    G3 = factor*(wall-wall/(2*alpha)+mid*(1-1/root(3)))
    threshold = delta*(1990-H3)-G3
    check("three phases", G3, ".134052498637", ".134052498638")
    check("full threshold", threshold, "17.8438586951", "17.8438586952")
    check("jump count ratio", (threshold-7)/cut, "140.81444644", "140.81444645")
    assert (threshold-7-140*cut).lo > F(".06")
    check("local excess", delta*(17-H3)-G3, ".00507863969", ".00507863970")
    assert (p-G3/(17-H3)).lo > F(".26890") > (2*q).hi
    tail = 2*factor*U
    check("tail", tail, ".7120948519", ".7120948520")
    check("20 interval cover", tail+11*p+gap+38*cut, "6.9032314838", "6.9032314839")
    check("10 interval cover", tail+15*p+10*gap, "6.98692", "6.98694")
    assert (delta*1989-gap-230*cut).lo > 0


def row_tests():
    """Horizontal coordinates in units of 1/32, for ell from 5 to 40."""
    for side in range(5*32, 40*32+1):
        length = F(side, 32)
        rows = isqrt((4*length**2/3) // 1)
        assert 3*rows**2 < 4*length**2 < 3*(rows+1)**2
        # Ordinary row gap is sqrt(3)/2 and the extra gap is nonnegative.
        # Thus only same and adjacent rows need horizontal tests.
        v = side % 16
        split = side // 64 - 1
        total = 0
        prev = []
        for j in range(rows+1):
            a = (j % 2) * 16
            b = a if side % 32 < 16 else 16-a
            last, rem = divmod(side-a-b-v, 32)
            assert not rem and 0 <= split < last
            row = [a+32*i+(v if i > split else 0) for i in range(last+1)]
            assert row[0] == a and row[-1] == side-b
            assert all(y-x >= 32 for x, y in zip(row, row[1:]))
            merged = sorted(prev+row)
            assert all(y-x >= 16 for x, y in zip(merged, merged[1:]))
            total += len(row)
            prev = row
        assert total >= (rows+1)*length
        assert 3*total**2 > 4*length**4
    print("1121 rational side lengths passed the row tests.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    constants()
    row_tests()
