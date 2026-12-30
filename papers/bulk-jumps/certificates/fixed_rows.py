"""Independent checks of FixedRows section 2 and the gap to the tangent.
Use an integer mesh of projection levels with worst-case upward jumps.
"""
from itertools import product
from fractions import Fraction as Q

def slice_check():
    total=0
    for moves in product((-3,-2,-1,0,1,2,3),repeat=6):
        down=[0]*37
        up=[0]*37
        x=18
        for a in moves:
            y=x+a
            counts=down if a<0 else up
            for j in range(min(x,y),max(x,y)):
                counts[j]+=1
            x=y
        assert all(z<=1+w for z,w in zip(down,up))
        assert sum(max(z-1,0) for z in down)<=sum(max(a,0) for a in moves)
        total+=1
    return total

def projection_check():
    # Side tilt lambda*b, projection error cost cap c1*b^2/d.
    # With K in a unit square diameter <2 and A the angle-count constant,
    # take c1=lambda/(100*A).  Check available physical loss.
    checks=0
    for A in (1,4,25,163,10**6):
        lam=Q(1,100)
        c1=lam/(100*A)
        for u,v in product(range(1,25),range(1,18)):
            b=Q(1,2**u)
            d=2**v
            eta=c1*b*b/d
            assert A*d/(lam*b)*eta+2*lam*b < b/4
            # Given e in a short edge, |e|<=1.1, at a junction subtract
            # the possible adverse projection of each lower priority block.
            k=Q(1,10)
            mid=k/(4*d)
            outer=mid*eta/4
            assert Q(11,10)*mid<k/(2*d)
            assert Q(11,10)*outer<mid*eta/2
            assert Q(1,10)*outer >= (k*c1/200)*b*b/d**2
            checks+=1
    return checks

if __name__=='__main__':
    print('crossing multiplicities',slice_check())
    print('side margins',projection_check())
