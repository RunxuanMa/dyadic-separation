"""Exact finite tests for TwoLimits. No modules outside the standard library."""
from fractions import Fraction as F
from functools import total_ordering
from math import isqrt

assert __debug__


@total_ordering
class Q:
    """a + b sqrt(3), with exact rational coefficients."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)

    def __repr__(self):
        return f"({self.a} + {self.b} sqrt(3))"

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __add__(self, other):
        if isinstance(other, Q):
            return Q(self.a+other.a, self.b+other.b)
        return Q(self.a+other, self.b)

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        if isinstance(other, Q):
            return Q(self.a*other.a+3*self.b*other.b,
                     self.b*other.a+self.a*other.b)
        return Q(self.a*other, self.b*other)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, Q):
            return self*Q(other.a, -other.b)/(other.a**2-3*other.b**2)
        return Q(self.a/other, self.b/other)

    def __eq__(self, other):
        t = self-other
        return not (t.a or t.b)

    def __lt__(self, other):
        t = self-other
        if t.b == 0:
            return t.a < 0
        if t.b < 0:
            return t.a <= 0 or t.a*t.a < 3*t.b*t.b
        return t.a < 0 and t.a*t.a > 3*t.b*t.b

    def floor(self):
        n, m = self.b.numerator, self.b.denominator
        k = isqrt(3*n*n)
        lower = (self.a+F(k if n >= 0 else -k-1, m)).__floor__()
        return lower+int(self >= lower+1)


s = Q(0, 1)
d, R = 2-s, (s-1)/2
rho, w = 1-2*d, d*d
base = R*(1-w)
a0, b0 = s/6, (3+s)/6
sm, lg = R-d*w, R+d*w
eps = F(1, 1000)


def frac(x):
    r = x-x.floor()
    assert 0 <= r < 1
    return r


def term(x):
    assert 0 < x < 1 and x != d and x != 2*d
    return w-4*x+2*int(x > d)+int(x > 2*d)


def induce():
    assert w == 4*d-1
    assert a0 == 4*w+a0*w*w and b0 == 10*w+w*(b0+2*a0*base)
    assert 13*rho == 6+w*rho and 15*rho == 7+w*(rho-1)
    cuts = [Q(), d, 2*d, Q(1)]
    for i in range(1, 16):
        for y in [0, d, 2*d, base, base+w]:
            t = (frac(y-i*rho)-base)/w
            if 0 < t < 1:
                cuts.append(t)
    cuts.sort()
    n = 0
    for l, h in zip(cuts, cuts[1:]):
        if l == h:
            continue
        for x in [(l+2*h)/3, (2*l+h)/3]:
            y = frac(x+rho)
            j = 13 if x < 2*d else 15
            t = base+w*x
            assert all(not base <= frac(t+i*rho) <= base+w for i in range(1, j))
            assert frac(t+j*rho) == base+w*y
            assert sum(term(frac(t+i*rho)) for i in range(j)) == (
                term(x)+w*(y-x)*(4*(x+y)+10))
        n += 1
    print("Return identity on", n, "open intervals")


def cover(intervals, a, b, bound):
    # Keep all one-sided limits. On each open piece the running oriented
    # sums are p-4*j*x in the positive direction, m+4*j*x in the negative.
    live = [(l, h, Q(), Q()) for l, h in intervals]
    tests = 0
    for j in range(1, bound+1):
        for sign in (1, -1):
            i = j-1 if sign > 0 else -j
            cuts = sorted([frac(c-i*rho) for c in (0, d, 2*d)]
                          + [frac(-sign*j*rho)])
            nxt = []
            for lo, hi, p, m in live:
                br = [lo]+[c for c in cuts if lo < c < hi]+[hi]
                for l, h in zip(br, br[1:]):
                    if l == h:
                        continue
                    assert l < h
                    tests += 1
                    x = (l+h)/2
                    t = term(frac(x+i*rho))+4*x
                    f, g = (p+t, m) if sign > 0 else (p, m-t)
                    delta = frac(x+sign*j*rho)-x
                    # Maximize over the parameter rectangle pointwise.
                    A, B = (a[1], b[1]) if delta > 0 else (a[0], b[0])
                    C = (f if sign > 0 else g)+delta*(A*delta+B)
                    D = -4*sign*j+2*delta*A
                    assert D != 0
                    if D > 0:
                        l = max(l, -C/D)
                    else:
                        h = min(h, -C/D)
                    # Equality of the two bounds would leave an isolated
                    # possible zero, so insist this never happens.
                    assert l != h
                    if h > l:
                        nxt.append((l, h, f, g))
            live = nxt
            if not live:
                print("Strict cover by step", j, "after", tests, "affine tests")
                return
    raise AssertionError(live)


def ties():
    for x, j, direction in [(sm, -8, 1), (sm, 97, -1),
                            (lg, 7, -1), (lg, -97, 1)]:
        lo, hi = min(0, j), max(0, j)
        for i in range(lo, hi+1):
            assert all(abs_q(frac(x+i*rho)-c) > eps for c in (0, d, 2*d, 1))
        delta = frac(x+j*rho)-x
        D = -4*j+2*a0*delta
        assert direction*D > 0
        C = (1 if j > 0 else -1)*sum(term(frac(x+i*rho)) for i in range(lo, hi))
        assert C+delta*(a0*(2*x+delta)+b0) == 0
        if x == sm:
            assert delta > 0
        else:
            # At the cut x-eps*v, divide the excess by v>0.
            assert -eps*D+delta*(F(2, 100)-1 if delta > 0 else -1) < 0
    print("Four exact ties and their strict signs off the fixed parameters")


def abs_q(x):
    return max(x, -x)


if __name__ == "__main__":
    induce()
    cover([(320*eps, R-2*eps), (R+2*eps, 1-R-2*eps), (1-R+2*eps, 680*eps)],
          (288*eps, 340*eps), (-680*eps, 0), 48)
    cover([(R-30*eps, sm-eps), (sm+eps, R-2*eps),
           (R+2*eps, lg-eps), (lg+eps, R+30*eps)],
          (288*eps, 289*eps), (650*eps, 789*eps), 69)
    ties()
