"""Exact verification of a fourth-root LOCAL maximum in the square.

Python 3.9+, standard library. Run with assertions enabled.
Coordinates are doubled and lie in Z[sqrt(3)]. The only inexact
calculations are the optional decimal approximations at the end.
"""
from fractions import Fraction as F
from itertools import combinations
from math import hypot, sqrt

if not __debug__:
    raise RuntimeError("Run without -O")

# A pair (a,b) represents a+b*sqrt(3). Coordinates below are doubled.
def sub(p,q):
    return (p[0]-q[0],p[1]-q[1])

def sign(p):
    a,b=p
    if not b or not a or a*b>=0:
        return (a+b>0)-(a+b<0)
    return (1 if a>0 else -1)*(1 if a*a>3*b*b else -1)

def norm2(x,y):
    a,b=x
    d,e=y
    return (a*a+d*d+3*(b*b+e*e),2*(a*b+d*e))

zero=(0,0)
side=(4,2)
X=[(zero,(1,0)),(zero,(1,2)),(zero,(3,2)),
   ((0,1),zero),((0,1),(2,2)),((0,1),side),
   ((1,0),(1,1)),((1,1),(0,1)),((1,1),(2,1)),((2,1),side)]
X += [(sub(side,X[i][0]),X[i][1]) for i in (7,8,6,3,4,5,0,1,2)]
n=len(X)
assert n==19
pairs=[]
walls=[]
# For velocities (u,sqrt(3)*v) write each contact row using its primitive
# integer coefficients in (u,v). Scale equals 3 times the primitive-row
# multiplier relative to a physical unit contact row, in Z[sqrt(3)].
scale=[]
rows=[]
for i,j in combinations(range(n),2):
    x,y=map(sub,X[i],X[j])
    comparison=sign(sub(norm2(x,y),(4,0)))
    assert comparison>=0
    if comparison:
        continue
    a,b=x
    d,e=y
    if y==zero:
        assert x in ((-2,0),(2,0))
        u,v,s=a//2,0,(3,0)
    elif x==zero:
        assert y in ((-2,0),(2,0))
        u,v,s=0,d//2,(0,1)
    elif a:
        assert abs(a)==abs(e)==1 and b==d==0
        u,v,s=a,3*e,(6,0)
    else:
        assert abs(b)==abs(d)==1 and a==e==0
        u,v,s=b,d,(0,2)
    line=[0]*(2*n)
    line[2*i:2*i+2]=[u,v]
    line[2*j:2*j+2]=[-u,-v]
    rows.append(line)
    pairs.append((i,j))
    scale.append(s)
for i,p in enumerate(X):
    for k,q in enumerate(p):
        assert sign(q)>=0 and sign(sub(side,q))>=0
        if q in (zero,side):
            line=[0]*(2*n)
            line[2*i+k]=1 if q==zero else -1
            rows.append(line)
            walls.append((i,))
labels=pairs+walls
assert len(pairs)==30 and len(walls)==11

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def flat(w):
    return [z for xy in w for z in xy]

def rank(A):
    # Exact rational elimination.
    basis={}
    for row in A:
        x=list(map(F,row))
        for i in range(len(x)):
            if x[i]:
                if i in basis:
                    x=[q-x[i]*p for q,p in zip(x,basis[i])]
                else:
                    basis[i]=[q/x[i] for q in x]
                    break
    return len(basis)

def check_stress(s,k):
    assert len(s)==len(rows) and min(s)>=0
    assert all(dot(s,column)==0 for column in zip(*rows))
    positive=[r for r,t in zip(rows,s) if t]
    assert rank(positive)==k
    return positive

s0=[3,1,1,2,1,1,2,3,10,3,2,1,1,8,4,4,2,8,1,3,1,3,1,1,3,10,2,1,2,1,
    4,3,3,12,12,0,12,12,4,3,3]
s1=[3,1,0,3,1,0,0,3,12,3,0,1,1,8,4,4,0,8,1,3,1,3,1,1,3,12,3,0,0,0,
    4,4,0,12,12,0,12,12,4,4,0]
P0=check_stress(s0,37)
assert [label for label,t in zip(labels,s0) if not t]==[(9,)]
w0=[zero]*n
w0[9]=(0,-1)
assert all(dot(row,flat(w0))==(label==(9,)) for label,row in zip(labels,rows))
# The kernel is a line, and the remaining wall selects its downward ray.
assert X[9][1]==side and any(y!=side for x,y in X)

def motion(b=0,M=0,N=0,x=0,y=0,r=0,s=0,p=0,q=0):
    # Each entry refers to a velocity (u,sqrt(3)*v).
    return [(0,-b),(0,-b),(x,y),(b,0),(-b,0),(M,0),
            (0,-b),(b,0),(-b,0),(p,q),(b,0),(-b,0),
            (0,b),(b,0),(-b,0),(-N,0),(0,b),(0,b),(r,s)]

P1=check_stress(s1,29)
assert len(P1)==30
active1=[i for i,label in enumerate(labels) if 9 not in label]
assert all(i in active1 or t==0 for i,t in enumerate(s1))
basis=[flat(motion(*[int(i==j) for j in range(9)])) for i in range(9)]
assert rank(basis)==9
assert all(dot(row,z)==0 for z in basis for row in P1)
# Thus motion parametrizes the entire kernel. Check the remaining
# inequalities and the two rows connecting point 9 separately.
for z in basis:
    b,M,N,x,y,r,s,p,q=[int(v==z) for v in basis]
    assert [dot(rows[i],z) for i in active1 if s1[i]==0]==[
        y+b,y-x-b,M-x-y,b+r+s,N+r-s,s-b,x,-r]
    assert [dot(row,z) for label,row in zip(labels,rows) if 9 in label]==[
        p-M,-N-p,-q]

# A relative interior motion certifies the unique residual stress ray.
w1=motion(1,3,3,F(1,4),2,F(-1,4),2)
assert all((dot(rows[i],flat(w1))==0 if s1[i] else
            dot(rows[i],flat(w1))>0) for i in active1)
# For every surviving equal-velocity contact, provide a strict opening.
# Each connected group is dilated around a point of its own wall.
base=[(zero,zero)]*n
for i in (12,16,17,18):
    base[i]=(side,zero)
for i in (5,9,15):
    base[i]=(zero,side)
for i,j in pairs:
    if 9 not in (i,j) and w1[i]==w1[j]:
        assert base[i]==base[j]  # velocity difference equals site difference
for i, in walls:
    if i!=9:
        for u,v in zip(X[i],base[i]):
            if u in (zero,side):
                assert u==v
print("PASS: 19 sites, 30 contacts, 11 walls, stressed ranks 37 and 29.")
print("PASS: strict local maximum of the distance sum, deletion depth 2.")

# Ordinary separation in the side-L square is 1+h. Here alpha is the
# downward displacement coefficient of point 9 in the h^(1/4) scale.
# Check mass and curvature of the physical residual stress. The six
# substitutions uniquely determine the homogeneous quadratic polynomial.
for b,M,N in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)]:
    w=motion(b,M,N)
    for k in (0,1):
        mass=energy=0
        for (i,j),t,f in zip(pairs,s1,scale):
            du,dv=sub(w[i],w[j])
            mass+=t*f[k]
            energy+=t*f[k]*(du*du+3*dv*dv)
        assert mass==3*(40,24)[k]
        assert energy==6*(0,2*(16*b*b+(M+b)**2+(N-b)**2))[k]
print("PASS: residual stress mass and quadratic form.")
# Decimal values are for display and are not used for verification.
c=sqrt(3)
L=2+c
alpha=(4/c+12/5)**.25
def val(x):
    return (x[0]+c*x[1])/2
g=sum((L-val(y))/hypot(L/2-val(x),L-val(y)) for i,(x,y) in enumerate(X) if i!=9)
print(f"Local loss coefficient in the unit square: {alpha*g/L**.75:.12f}")

# A better right-trace competitor. In the unit square use coordinates
# divided by 100. Its smallest distance is 27/100 > 2-sqrt(3).
from math import isqrt
Z=[(x+11*(i%2),25*i) for i in range(5) for x in (0,27,62,89)
   if (i,x)!=(2,62)]
assert len(Z)==19 and all(0<=t<=100 for pair in Z for t in pair)
D=[(x-u)**2+(y-v)**2 for (x,y),(u,v) in combinations(Z,2)]
assert min(D)==27**2 and sign((-173,100))>0
# Enclose both scores with integer comparisons.
T=10**8
lower=sum(isqrt(q*T*T) for q in D)
assert lower>115*100*T
# 2L is the original doubled side. A bound on each doubled distance
# is obtained by replacing sqrt(3) with a rational bound of correct sign.
lo=isqrt(3*T*T)
upper=0
for p,r in combinations(X,2):
    a,b=norm2(*map(sub,p,r))
    upper+=isqrt((a*T+b*(lo+(b>0)))*T)+1
assert upper<110*(4*T+2*lo)
print("PASS: local score < 110, strictly right-feasible competitor score > 115.")
