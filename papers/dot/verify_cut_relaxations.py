"""Rational counterexample to convexifying strict competitors at first n=6 jump.
All distance bounds use integer square roots. Both certificates below use only the Python standard library and exact arithmetic.
"""
from fractions import Fraction as Q
from math import isqrt
from itertools import combinations

M = 1000
Y = [(0,0),(550,0),(1000,317),(1000,1000),(0,1000),(500,770)]
R = [(M-y,x) for x,y in Y]

def dist2(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))
def sqrt_bounds(r, q=10**8):
    """Strictly outward rational enclosure of sqrt(r) for nonnegative rational r."""
    r=Q(r)
    l=isqrt(r.numerator*q*q//r.denominator)
    return Q(l,q), Q(l+1,q)
def score_bounds(P,weights):
    lows=Q(0); highs=Q(0)
    for (x,w),(y,v) in combinations(zip(P,weights),2):
        l,u=sqrt_bounds(Q(dist2(x,y),M*M))
        lows+=w*v*l;highs+=w*v*u
    return lows,highs
assert min(dist2(x,y) for x,y in combinations(Y,2))>=550**2
# d=(sqrt(7)-1)/3; h=(1-d)/2 because the central contact reaches equality.
dl,du=(x/3-Q(1,3) for x in sqrt_bounds(7))
assert du<Q(55,100)
hl,hu=(1-du)/2,(1-dl)/2
# F6(d)=4+2sqrt(2)+4(d+sqrt(1/4+(1-h)^2))+d
l2,u2=sqrt_bounds(2)
ls,us=sqrt_bounds(Q(1,4)+(1-hl)**2)
lower,upper=score_bounds(Y+R,[Q(1,2)]*12)
Xupper=4+2*u2+5*du+4*us
assert upper<Q("13.37120640")
assert lower>Q("13.37120623")
assert Xupper<Q("13.25813961")
assert lower-Xupper>Q("0.11306662")
print("min spacing squared =", Q(min(dist2(x,y) for x,y in combinations(Y,2)),M*M))
print("d upper =", float(du), "F6(d) rigorous upper =",float(Xupper))
print("mixture rigorous interval =",float(lower),float(upper))
print("rigorous relaxation excess >",float(lower-Xupper))

from math import gcd
from functools import cmp_to_key
from collections import Counter

M=10**9
# Rational configuration rounded from branch VI at epsilon=2-sqrt(2)+1e-6.
# Coordinates are explicit constants; proof checks separation independently.
Y=[(0,0),(0,M),(585787438,M),(M,585784023),(998000000,0),(366919471,456636652)]
rl,ru=sqrt_bounds(2,10**18)
el,eu=2-ru,2-rl
d2min=min(sum((a-b)**2 for a,b in zip(p,q)) for p,q in combinations(Y,2))
print('min separation squared', Q(d2min,M*M), 'e upper',float(eu))
assert Q(d2min,M*M)>eu*eu
assert all(0<=x<=M and 0<=y<=M for x,y in Y)
# Rigorous upper on actual score at e using a rational approximant to P5.
er=(el+eu)/2;br=1-er
P=[(0,0),(er,0),(1,br),(1,1),(br,1),(0,er)]
upper=Q(0)
for p,q in combinations(P,2):
    d2=sum((a-b)**2 for a,b in zip(p,q))
    # Each approximated site is within 2*(eu-el) in Euclidean norm.
    upper+=sqrt_bounds(d2,10**15)[1]+4*(eu-el)
print('F6(e) upper',float(upper))
# Weighted sites for D4, weight = multiplicity/8
A=Counter()
for rot in range(4):
    for x,y in Y:
        A[x,y]+=1;A[M-x,y]+=1
    Y=[(M-y,x) for x,y in Y]
A=dict(A); P=list(A)
rays={(1,0),(-1,0)}
def add_ray(x,y):
    if y<0 or (y==0 and x<0):x,y=-x,-y
    if not (x or y):return
    g=gcd(x,y);rays.add((x//g,y//g))
for (x,y),(u,v) in combinations(P,2): add_ray(y-v,u-x)
def cmp(a,b):
    if a==b:return 0
    if a==(1,0) or b==(-1,0):return -1
    if b==(1,0) or a==(-1,0):return 1
    c=a[0]*b[1]-a[1]*b[0]
    return -1 if c>0 else 1
rays=sorted(rays,key=cmp_to_key(cmp))
# On each open sector, order along projection is fixed.
# coefficient vector B such that integral in line offset equals B.e_theta.
def coeff(a,b):
    direction=(a[0]+b[0],a[1]+b[1])
    if direction==(0,0):direction=(0,1)
    S=sorted(P,key=lambda p:p[0]*direction[0]+p[1]*direction[1])
    mass=0; bx=Q(0);by=Q(0)
    for p,q in zip(S,S[1:]):
        mass+=A[p]
        z=Q(mass,8);f=z*(6-z)-(z%1)*(1-z%1)
        bx+=f*(q[0]-p[0])/M;by+=f*(q[1]-p[1])/M
    return bx,by
# Integration by boundary telescoping; integral of the unit projection direction = (sin b - sin a, cos a - cos b).
C=[coeff(a,b) for a,b in zip(rays,rays[1:])]
low=Q(0);high=Q(0)
for k,(x,y) in enumerate(rays):
    before=C[k-1] if k else (0,0)
    after=C[k] if k<len(C) else (0,0)
    val=((before[0]-after[0])*y-(before[1]-after[1])*x)/2
    val=Q(val)
    dl,du=sqrt_bounds(x*x+y*y,10**15)
    lo,hi=sorted([val/dl,val/du])
    low+=lo;high+=hi
print('rays',len(rays),'support',len(P),'rigorous integerized interval',float(low),float(high))
print('excess lower',float(low-upper))
assert low>Q("12.94636051777831")
assert high<Q("12.94636051777833")
assert upper<Q("12.94457898350564")
assert low-upper>Q("0.00178153427")
