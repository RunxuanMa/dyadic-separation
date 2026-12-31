"""Exact exponent and local step tests for TieredRefill and MiddlePower.

These are finite checks, not a replacement for the packing or force proofs.
"""
from fractions import Fraction as Q
from itertools import product

one = Q(1)
ep = Q(".00001")
A = -Q(4, 7)
U = Q(".864")
k = Q(".508")
d = Q(".889")


def refill():
    w = Q(".788")
    r = Q(".576")
    assert 2*w == 1+r
    top = 0
    cost = [w-1, 2*Q(".490")-1, w+r-1+A, w+r-2, 2*w-2,
            2*(w+r)-3, 2*r-1-Q(".260")]
    for line in [(".490", ".535", ".260", ".125"),
                 (".535", ".565", ".315", ".155"),
                 (".565", ".576", ".351", ".175")]:
        a,b,c,e = map(Q, line)
        assert top in (0,a) and b > a and 2*e<c and w-c>1-a
        top = b
        cost.append(2*b-1-e)
    assert top==r
    assert max(cost) == -Q(".020")
    assert max(cost[-3:]) == -Q(".023")
    assert r+max(cost) == Q(".556")
    assert (1+max(cost))/2+k-1 == -Q(".002")
    print("refill and inner dyadic costs", cost)


def angular():
    # A set with at least 99% of consecutive positions realizes every
    # difference up to half its interval by intersection.
    for h in range(2, 50001, 2):
        assert 2*((h+1)//100)<h+1-h//2
    # In doubled horizontal and integral row coordinates, the two children
    # of the last horizontal segment are slants, and all turns add exactly.
    rays = [(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
    for i, u in enumerate(rays):
        l, r = rays[i-1], rays[(i+1)%6]
        assert tuple(x+y for x,y in zip(l,r))==u
        if not u[1]:
            assert r[1]*l[1]==-1
    print("directions checked")


def middle():
    # Each check is affine or the maximum of affine functions on the interval.
    gap, direct, square = [], [], []
    for v in (Q(".300"), Q(".444")):
        b = v+ep
        r = 1-v
        assert r<U and b<U and 2*v<1
        assert Q(".432")-v < v
        assert 1+2*A<U and A+b<0
        assert max(U+r-2, r+U/2-1, A+b) < U+A
        assert d+U+r-2 <= k
        e = [A,b-1,-Q(8,9)+(U+A)*4/9+b*5/9,
             -Q(2,3)+b+A*2/3, -one/2+A+(r+b)/2, r-2]
        gap.extend(e)
        direct.extend([A+k,2*b-U+A+k,b-1+k,Q("-.511")+k])
        for load,power in product([r+Q(".890"), 2*b+k], [b+A+k, 2*A+2-U]):
            square.append(-2+load+power)
    assert max(gap) < -Q(".512")
    assert max(direct) <= -Q(".003")
    assert max(square) < -Q(".006")
    print("gap, direct and squared root", max(gap), max(direct), max(square))
    assert 1-d==Q(".111")<one/9


if __name__ == "__main__":
    refill()
    angular()
    middle()
