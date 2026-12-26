"""Exact check for the sixteen-site local fourth root. Python 3.10+, standard library."""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations

# Q(sqrt(2),sqrt(3)), basis 1,sqrt(2),sqrt(3),sqrt(6).
class K(tuple):
    def __new__(cls,*a):
        return tuple.__new__(cls,tuple(map(F,a))+(F(0),)*(4-len(a)))
    def __bool__(x): return any(x)
    def __neg__(x): return K(*(-a for a in x))
    def __add__(x,y):
        if not isinstance(y,K): y=K(y)
        return K(*(a+b for a,b in zip(x,y)))
    __radd__=__add__
    def __sub__(x,y): return x+(-y)
    def __rsub__(x,y): return (-x)+y
    def __mul__(x,y):
        if not isinstance(y,K): y=K(y)
        if not x or not y:return ZERO
        a,b,c,d=x
        e,f,g,h=y
        return K(a*e+2*b*f+3*c*g+6*d*h,a*f+b*e+3*(c*h+d*g),
                 a*g+c*e+2*(b*h+d*f),a*h+d*e+b*g+c*f)
    __rmul__=__mul__
    def inv(x):
        a,b,c,d=x
        y=K(a,-b,c,-d)
        u,_,v,_=x*y
        z=y*K(u,0,-v)
        D=u*u-3*v*v
        assert x*z==K(D) and D
        return K(*(t/D for t in z))
    def __truediv__(x,y):
        return x*(y.inv() if isinstance(y,K) else F(1,y))
    def sign(x):
        def s(a):return (a>0)-(a<0)
        def t(a,b):
            if not a or not b or s(a)==s(b):return s(a) or s(b)
            return s(a)*s(a*a-2*b*b)
        a,b,c,d=x
        p,q=t(a,b),t(c,d)
        if p*q>=0:return p or q
        return p*t(a*a+2*b*b-3*c*c-6*d*d,2*a*b-6*c*d)
    def __repr__(x):
        return '('+','.join(map(str,x))+')'

ZERO=K(0)
ONE=K(1)
def dot(a,b):return sum((x*y for x,y in zip(a,b)),ZERO)
def sub(a,b):return [x-y for x,y in zip(a,b)]
def trans(A):return list(zip(*A))
def null(A):
    B=[list(r) for r in A]
    piv=[]
    for j in range(len(B[0])):
        i=len(piv)
        k=next((k for k in range(i,len(B)) if B[k][j]),None)
        if k is None:continue
        piv.append(j)
        B[i],B[k]=B[k],B[i]
        c=B[i][j].inv()
        B[i]=[x*c for x in B[i]]
        for r in range(len(B)):
            if r!=i and B[r][j]:
                c=B[r][j]
                B[r]=[x-c*y for x,y in zip(B[r],B[i])]
    def vec(j):
        v=[ZERO]*len(B[0]);v[j]=ONE
        for i,k in enumerate(piv):v[k]=-B[i][j]
        return v
    return [vec(j) for j in range(len(B[0])) if j not in piv]

A=K(0,1,0,1)/4 # cos 15 degrees
B=K(0,-1,0,1)/4 # sin 15 degrees
C=A-B
L=2*A+2*C
D=A+C
X=[(ZERO,ZERO),(ZERO,2*C),(ZERO,L),(B,L-A),(C,C),(A,D),(A,L-B),
   (2*C,ZERO),(D,A),(2*A,L),(L-A,B),(L-A,D),(L-C,L-C),
   (L,ZERO),(L,2*A),(L,L)]
n=len(X)
def rows():
    R={}
    for i,j in combinations(range(n),2):
        d=sub(X[i],X[j])
        c=(dot(d,d)-1).sign()
        assert c>=0
        if c==0:
            v=[ZERO]*(2*n)
            v[2*i:2*i+2]=d
            v[2*j:2*j+2]=[-z for z in d]
            R[i,j]=v
    for i,P in enumerate(X):
        for a,t in enumerate(P):
            assert t.sign()>=0 and (L-t).sign()>=0
            if t==ZERO or t==L:
                v=[ZERO]*(2*n)
                v[2*i+a]=ONE if t==ZERO else -ONE
                R[i,-a-1]=v
    return R

R=rows()
F0={e:r for e,r in R.items() if e not in [(1,5),(4,5)]}
R1={e:r for e,r in R.items() if 5 not in e}
F1={e:r for e,r in R1.items() if 10 not in e and 13 not in e}
def ray(k,x,y):
    v=[ZERO]*(2*n)
    v[2*k:2*k+2]=[x,y]
    return v

def add(u,v):return [x+y for x,y in zip(u,v)]
def dif(u,i,j):return sub(u[2*i:2*i+2],u[2*j:2*j+2])
def stress(rows):
    M=list(rows.values())
    B=null(trans(M))
    w=[sum(c,ZERO) for c in trans(B)]
    assert all(t.sign()>0 for t in w)
    assert not any(dot(row,w) for row in trans(M))
    return len(M)-len(B),w

def lo(x,n=10**11):
    # For each algebraic number x, return a lower rational bound with gap <= 1/n.
    a=-n
    while (x-K(F(a,n))).sign()<0:a*=2
    b=n
    while (x-K(F(b,n))).sign()>=0:b*=2
    while b-a>1:
        c=(a+b)//2
        if (x-K(F(c,n))).sign()>=0:a=c
        else:b=c
    return F(a,n)
def rootbounds(z,n=10**9):
    # Exact square-root bracket in units of 1/n.
    assert z.sign()>=0
    a=isqrt(int(lo(z,n*n)*n*n))
    assert (z-K(F(a*a,n*n))).sign()>=0 and (K(F((a+1)**2,n*n))-z).sign()>0
    return F(a,n),F(a+1,n)
def score(P,scale):
    low=high=F(0)
    for x,y in combinations(P,2):
        v=sub(x,y)
        p,q=rootbounds(dot(v,v)/(scale*scale))
        low+=p; high+=q
    return low,high
def gradient():
    low=high=F(0)
    for j in range(n):
        if j==5:continue
        v=sub(X[5],X[j])
        s=sum(v,ZERO)
        p,q=rootbounds((s*s)/dot(v,v))
        if s.sign()<0:low-=q;high-=p
        elif s.sign()>0:low+=p;high+=q
    return low,high
def check():
    assert (L-3).sign()>0
    assert len(R)==35 and sum(j>=0 for i,j in R)==23
    # Every row in F0 vanishes on the initial cone. Its kernel is one-dimensional.
    r,_=stress(F0)
    assert r==31 and len(F0)==33
    v=ray(5,ONE,ONE)
    assert all(not dot(row,v) for row in F0.values())
    assert all(dot(row,v).sign()>0 for e,row in R.items() if e not in F0)
    assert {e for e in R if e[1]<0 or not any(dif(v,*e))}==set(R1)
    # The next cone is contained in the kernel of F1. Modulo the free coordinates
    # at sites 5, 10, 13 the kernel is a line. Normalize z by z[14,y] = -1.
    r,w=stress(F1)
    assert r==25 and len(F1)==26
    z=[-x for x in null(F1.values())[-1]]
    assert z[2*14+1]==-ONE and all(not dot(row,z) for row in F1.values())
    assert all(not any(z[2*i:2*i+2]) for i in [5,10,13])
    assert all(i not in [5,10,13] and j not in [5,10,13] for i,j in F1)
    assert all(any(dif(z,i,j)) for i,j in F1 if j>=0)
    assert all(dot(row,z).sign()>=0 for row in R1.values())
    # A single witness for dropping all contacts and precisely two wall rows.
    u=add(add(z,ray(10,-ONE/16,ZERO)),ray(13,-ONE/32,ONE/32))
    assert all(dot(row,u).sign()>0 for e,row in R1.items() if e not in F1)
    assert all(any(dif(u,i,j)) for i,j in R1 if j>=0)
    # z is the positive orientation: if v1=q*z+free, then q>=0.
    # Rows 7-10,8-10,10-13 and the two walls of 13 have positive weights
    # whose weighted sum cancels all free variables and equals 3sqrt(2)q/4.
    subset=[(7,10),(8,10),(10,13),(13,-1),(13,-2)]
    rt3=K(0,0,1)
    weights=[ONE,ONE,rt3,A*rt3,B*rt3]
    r=[dot(c,weights) for c in trans([R1[e] for e in subset])]
    assert all(t.sign()>0 for t in weights)
    assert not any(r[2*i+j] for i in (5,10,13) for j in (0,1))
    assert dot(r,z)==3*C/2
    # The constraints on 3-5,5-8 sum to -3sqrt(2)q/4+2t^2 >= 0.
    r=add(R[3,5],R[5,8])
    assert not any(r[2*i+j] for i in (5,10,13) for j in (0,1))
    assert dot(r,z)==-3*C/2
    assert dot(R[3,5],ray(5,ONE,ZERO))==C
    # At the last scale the only compatibility condition is the stress w.
    a=b=ZERO
    for (i,j),c in zip(F1,w):
        if j<0:continue
        d=dif(z,i,j)
        a+=c
        b+=c*dot(d,d)
    assert a==K(0,9,0,3) and b==K(0,15)
    q2=2*a/b
    assert q2==K(6,0,2)/5
    # Rational enclosures, with no floating-point decisions.
    gl,gh=gradient()
    assert F('-3.313919')<gl<=gh<F('-3.313918')
    # Unit-square coefficient = -g * (9 q^2 / (32 L^3))^(1/4).
    factor=q2*9/(32*L*L*L)
    assert (factor*((-gh)**4)-K(F('1.144172')**4)).sign()>0
    assert (factor*((-gl)**4)-K(F('1.144173')**4)).sign()<0
    xl,xh=score(X,L)
    yl,yh=score([(K(i),K(j)) for i in range(4) for j in range(4)],K(3))
    assert F('82.533150')<xl<=xh<F('82.533151')
    assert F('85.675305')<yl<=yh<F('85.675306')
    assert yl-xh>F('3.142154')
    print('PASS. 16 points, 23 contacts, 12 walls, positive stress ranks 31 and 25.')
    print('Deletion depth 2. Local unit-square loss coefficient in (1.144172,1.144173).')
    print('Score (82.533150,82.533151), grid (85.675305,85.675306).')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O so assertions are enabled.')
    check()
