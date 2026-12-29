"""Exact checks for ShiftWindow. The geometric existence arguments are analytic."""
from fractions import Fraction as F
from itertools import product

# Maximal beta at both ends and the breakpoint of its two affine bounds.
for gamma in [F(1,10), F(99,600), F(1,6)]:
    beta = min(F(1,1000), (1-6*gamma)/10)
    assert 6*gamma+3*beta <= 1
    assert 6*gamma+3*beta < 1 or gamma == F(1,6)
    assert gamma+beta+F(1,1000) < 1-2*gamma
    assert F(483,1000) < 1-2*gamma
    assert F(22,100)-F(24,1000) > gamma
    assert gamma+beta < F(22,100)

# Illustrative scaled endpoint configurations in integer units.
# epsilon=4, delta=64. Units of x and w are equal.
eps = 4
delta = 64
R = 1200
D1 = 509
astar = R+10*delta
mid = 50000
assert 2*D1 < R
total = 0
for d1,d2 in product((8,9,10), repeat=2):
    a = astar+d1*eps
    b = astar+d2*eps
    for x in (0,1,a-1,a,a+1,2*a,mid-2*astar,mid):
        for y in (0,1,a+b+eps-x-1,a+b+eps-x,x,x+2*astar+eps,mid):
            if min(x,y)<0 or max(x,y)>mid or abs(x-y)>2*astar+eps:
                continue
            if x+y >= a+b+eps:
                for X,Y in product(range(max(0,x-1),x+2), range(max(0,y-1),y+2)):
                    assert a+b-abs(X-Y) >= 10*eps
                    assert X+Y>a+b
                    for w in (-a,0,b):
                        loc = max(X-a-w,Y-b+w)
                        assert loc <= mid-R-9*delta+abs(w)
                    total += 1
            else:
                assert a+b-2*D1 >= abs(abs(y-x)-2*D1)+10*eps
                total += 1

# Arbitrary sequences including repeated values and nonmonotone ones.
windows = 0
for values in product(range(4), repeat=7):
    for r in range(1,4):
        count = len(values)-r
        diff = [x-y for x,y in zip(values,values[r:])]
        assert sum(diff) == sum(values[:r])-sum(values[count:])
        if min(diff)<-2:
            continue
        lengths = [min(5,s+2)+2 for s in diff]
        assert 2 <= min(lengths)
        assert sum(lengths) <= 4*count + 3*r
        windows += 1
print(f"ShiftWindow: {total} endpoint cases and {windows} shifted sums OK.")
