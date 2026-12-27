"""First returns and directional derivative bounds for ScoreSteps.md.

Python standard library. Circle coordinates use (a+b*sqrt(3))/78.
No floating point operation enters any comparison.
"""
from fractions import Fraction as F
from math import isqrt
from typing import NamedTuple

if not __debug__:
    raise SystemExit("Run without -O.")


class Number(NamedTuple):
    a: int
    b: int = 0

    def __add__(self, y):
        return Number(self.a+y.a, self.b+y.b)

    def __sub__(self, y):
        return Number(self.a-y.a, self.b-y.b)

    def __rmul__(self, k):
        return Number(k*self.a, k*self.b)

    def negative(self):
        a, b = self
        if b > 0:
            return a < 0 and a*a > 3*b*b
        if b < 0:
            return a <= 0 or a*a < 3*b*b
        return a < 0


def le(x, y):
    return not (y-x).negative()


def disjoint(l, h, a, b):
    # Open intervals. Endpoints of the induced map are handled separately.
    return le(h, a) or le(b, l)


one = Number(78)
z = Number(18, 2)
right = Number(6, 5)  # z - (1-3z)/2
left = Number(39)+z
width = Number(15, -7)
shift = 11*z-3*one
assert 2*right == 5*z-one and 2*width == 2*one-7*z
assert shift == Number(-width.a+3*width.b, width.a-width.b)
assert le(Number(0), shift) and le(shift, width)
assert le(2698*one, 100000*shift)
assert 2*(right+width) == one-2*z
assert right+left+width == one
for start, other, delay in [(right, left, 13), (left, right, 16)]:
    for lo, hi, target, steps, delta in [
            (start, start+width-shift, start, 11, shift),
            (start+width-shift, start+width, other, delay, shift-width)]:
        assert (lo-hi).negative() and le(Number(0), lo) and le(hi, one)
        for j in range(1, steps):
            for turn in range(-1, steps+2):
                for base in (right, left):
                    x = base+turn*one
                    assert disjoint(lo+j*z, hi+j*z, x, x+width)
        change = start+steps*z-target-delta
        assert change.b == 0 and change.a % 78 == 0
        assert le(start, lo+delta) and le(hi+delta, start+width)
print("Checked first returns 11, 13, 16 and induced rotation sqrt(3)-1")

# For x,q in units 1/100, enclose x / sqrt(x*x+(q*j/H)^2).
H = 2048
S = 10**12


def ratio(x, q, j):
    n = (x*H)**2
    return isqrt((S*S*n)//(n+(q*j)**2))


def lower(x, y):
    return sum(F(q*sum(ratio(w, q, j) for j in range(1, H+1)), 100*H*S)
               for q in (y, 100-y) for w in (x, 100-x))


# Integrate U_11 at x=y=1/2 over transverse differences with density 1-|v|.
upper = F(2*sum((2*H-2*j-1)*(ratio(50, 100, j)+1)
                for j in range(H)), H*H*S)
assert upper < F(166, 100)
assert lower(25, 44) > F(164, 100) and lower(44, 25) > F(164, 100)
s, S3 = F(173205080, 10**8), F(173205081, 10**8)
assert s*s < 3 < S3*S3
K = 3+4*s
C = 39*s/128
a, b = F(445, 1000), F(48, 100)
assert a/S3 > F(1, 4)
Z = F(1, 2)
# The bounds .336 and .067 are checked in ../check_vacancy_score.py.
margin = F(336-67, 1000)-2*F(166, 100)*((Z-a/S3)**2+(Z-a)**2/3)
assert 4*K*C*margin > F(145, 100)
D = F(185, 10)
assert 16*K*C/S3*F(164, 100)*((Z-b/s)+(Z-b)/S3) > D
assert 11*D > 200 and F(1682, 100)*D > 300
assert F(141, 100)**2 < 2
assert (b-a)*D > F(64, 100)
assert F(2698, 100000)*F(1682, 100)*(b-a)*D > F(29, 100)
print("Checked A'' < 1.66, both pure second derivatives > 1.64 on the rectangles")
print("Checked f(.445) > 1.45, f' > 18.5 and the two jump-mass thresholds")
