"""Check the two partial-edge cancellations with exact rational data."""
from fractions import Fraction as Q
from itertools import product

def clamp(z,l,r):
    return max(l,min(r,z))

def test(x0,x1,y0,y1,l,r):
    # Scale the row separation to 1. Both endpoints on the central row.
    # phi(x)=x^2. Auxiliary function at the two endpoints.
    p0=clamp(y0,l,r)-clamp(0,l,r)
    p1=clamp(y1,l,r)-clamp(0,l,r)
    dx=x1-x0
    dy=y1-y0
    approx=(p1-p0)*(x1**2-x0**2)
    corr=dx*(2*x1*p1-2*x0*p0)
    assert approx-corr==-dx**2*(p0+p1)
    if dy:
        t0=(clamp(y0,l,r)-y0)/dy
        t1=(clamp(y1,l,r)-y0)/dy
        if t0==t1:
            assert approx==0
            return
        assert 0<=t0<t1<=1
        exact=dy*((x0+t1*dx)**2-(x0+t0*dx)**2)
        assert abs(exact-approx)<=abs(dy)*dx**2
        if t0==0 and t1==1:
            assert exact==approx
    else:
        assert approx==0

cuts=[Q(k,16) for k in range(-3,4)]
rows=cuts[1:-1]
checks=0
for l,r in product(cuts,repeat=2):
    if l>=r:
        continue
    for i,step,y0,y1 in product(range(-2,3),(-1,1),rows,rows):
        test(Q(i,3),Q(i,3)+Q(step,2),y0,y1,l,r)
        checks+=1
assert Q(2,40)-1+Q(5,6)==-Q(7,60)
assert Q(1,40)-1+Q(5,6)<0
print(f"ClampedCuts: {checks} signed and partially intersected segments OK.")
