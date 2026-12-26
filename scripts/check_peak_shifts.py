"""Exact affine interval tests for the last horizontal shifts in InfiniteJumps.md."""
from fractions import Fraction as F
from itertools import product
assert __debug__

# Every comparison is affine in z and in the phase. The endpoints are
# included so both one-sided limits are checked on each indicated strip.
LOW = F(27518078,10**8)
HIGH = F(27518080,10**8)
assert 0 < 39*LOW-9 < 39*HIGH-9
assert (39*LOW-9)**2 < 3 < (39*HIGH-9)**2

words = [
    (18, '313231313313132313', 380),
    (19, '1313231313313132313', 421),
    (19, '1313231313313231313', 419),
]


def cuts(z):
    return [(1-3*z)/2, 37*z/2-5, 4*z-1, F(1,4)-z/2]


def compare(x, z, word):
    # dist to Z/2. On either side of zero modulo 1/2 the
    # four possible breakpoints are +-z/2 and +-(1/2-z).
    y = x % F(1,2)
    w = F(1,2)-z
    if word == '3':
        return y <= z/2 or y >= F(1,2)-z/2
    if word == '1':
        return z/2 <= y <= w or z <= y <= F(1,2)-z/2
    return w <= y <= z


for index,(h, word, total) in enumerate(words):
    assert len(word)==h and sum(i*int(v) for i,v in enumerate(word,1))==total
    corners = [(z,cuts(z)[index+j]) for z,j in product((LOW,HIGH),(0,1))]
    for z in (LOW,HIGH):
        a,b,c,d = cuts(z)
        assert 0 < a < b < c < d < z/2 < F(1,2)-z < F(1,4)
        assert 4*h*(h+1)*z - total < -F(72,100)
    # A duplicated phase at j=1 or -h has distance in [d,z/2].
    for j in (1,-h):
        assert any(all(cuts(z)[-1] <= sign*(a+j*z-F(n,2)) <= z/2
                       for z,a in corners)
                   for n,sign in product(range(-20,5),(-1,1)))
    for j,char in enumerate(word,1-h):
        # Use one fixed translate of the appropriate closed interval
        # for the whole trapezoid. Hence endpoint comparisons suffice.
        if char=='3':
            allowed=[lambda z:(-z/2,z/2)]
        elif char=='1':
            allowed=[lambda z:(z/2,F(1,2)-z),
                     lambda z:(z,F(1,2)-z/2)]
        else:
            allowed=[lambda z:(F(1,2)-z,z)]
        assert any(all(fn(z)[0] <= a+j*z-F(n,2) <= fn(z)[1]
                       for z,a in corners)
                   for n,fn in product(range(-20,5),allowed))
        assert all(compare(a+j*z,z,char) for z,a in corners)
    print(index+1, h, word, total)
assert 39*F(1,50)-2*F(72,100)<-F(1,50)
assert F(2,1)*9*F(1,50)*F(29,100)*F(39,64)>F(1,100)
