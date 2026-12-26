"""Verifier for the 30-degree theorem. Python 3.10+, standard library.
Run with the companion data file in the same directory. No floating point.
The checker enumerates supports anew. Hints certify exclusions, never coverage.
"""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
from math import isqrt
import json
if not __debug__: raise RuntimeError("Run without -O")

# In each coordinate (i,j) denotes (i+j*sqrt(3))/2. Distances use these doubled units.
Z=(0,0)
def sg(a,b):
    if a*b>=0:return (a+b>0)-(a+b<0)
    return (1 if a>0 else -1)*(1 if a*a>3*b*b else -1)
def minus(p,q):return (p[0]-q[0],p[1]-q[1])
def dist2(P,Q):
    a,b=minus(P[0],Q[0]);c,d=minus(P[1],Q[1])
    return (a*a+c*c+3*(b*b+d*d),2*(a*b+c*d))
def gap(P,Q):
    x,y=dist2(P,Q)
    return sg(x-4,y)
# Directions in counterclockwise order, 30 degrees apart.
def rot(P):return (minus(Z,P[1]),P[0])
dirs=[((2,0),Z),((0,1),(1,0)),((1,0),(0,1))]
for i in range(9):dirs.append(rot(dirs[i]))
ints=[(1,0),(1,1),(1,3),(0,1),(-1,3),(-1,1)]
ints+=[(-x,-y) for x,y in ints]
def direction(P,Q):return dirs.index(tuple(map(minus,Q,P)))
def walls(P,L):
    return ((64 if P[0]==Z else 1 if P[0]==L else 0)
            | (512 if P[1]==Z else 8 if P[1]==L else 0))
def bits(b):
    while b:
        h=b&-b
        yield h.bit_length()-1
        b-=h
def local(f):
    # All directions lie in a closed semicircle iff there are five consecutive
    # missing directions. Then only opposite pairs can balance.
    b=f|(f<<12)
    return (f&(b>>6)) if any((b>>i)&31==0 for i in range(12)) else f
BAL=list(map(local,range(4096)))
def two(f):return ((f|f>>6)&63).bit_count()>1
def orbits(X,L):
    for x,y in product((False,True),repeat=2):
        Y=[(minus(L,a) if x else a,minus(L,b) if y else b) for a,b in X]
        yield tuple(sorted(Y))
        yield tuple(sorted((b,a) for a,b in Y))
def canon(X,L):return min(orbits(X,L))

def enumerate_sets(L,p,q):
    m,k=L
    A=list(product(range(m+1),range(k+1)))
    V=[(x,y) for x,y in product(A,A) if (x[0]+y[1])%2==p and (x[1]+y[0])%2==q]
    n=len(V)
    W=[walls(P,L) for P in V]
    adj=[{} for _ in V];conf=[0]*n
    for i,j in combinations(range(n),2):
        g=gap(V[i],V[j])
        if g<0:
            conf[i]|=1<<j;conf[j]|=1<<i
        elif g==0:
            a=direction(V[i],V[j])
            adj[i][a]=j;adj[j][(a+6)%12]=i
    F=[W[i]+sum(1<<d for d in adj[i]) for i in range(n)]
    def trim(U,f):
        todo=U
        while todo:
            h=todo&-todo;todo-=h
            i=h.bit_length()-1
            t=BAL[f[i]]
            for a in bits((t^f[i])&~W[i]):
                j=adj[i][a]
                f[j]&=~(1<<((a+6)%12));todo|=1<<j
            f[i]=t
            if not t:U&=~h
        return U
    def drop(U,f,B):
        for i in bits(B):
            for a in bits(f[i]&~W[i]):
                j=adj[i][a];f[j]&=~(1<<((a+6)%12))
            f[i]=0
        return U&~B
    def branch(U,R,f):
        U=trim(U,f)
        if R&~U or not U:return
        g=f.copy()
        T=drop(U,g,sum(1<<i for i in bits(U) if not two(g[i])))
        T=trim(T,g)
        if not T:return
        if U==R:
            yield tuple(V[i] for i in bits(U))
            return
        def priority(i):
            a=(U&conf[i]).bit_count()
            return 1000*bool(a)+a+100*((T>>i)&1)+20*W[i].bit_count()
        i=max(bits(U&~R),key=priority)
        h=1<<i
        b=f.copy()
        yield from branch(drop(U,b,U&conf[i]),R|h,b)
        yield from branch(drop(U,f,h),R,f)
    yield from branch((1<<n)-1,0,F)
def levels():
    for k in range(1,5):
        for m in range(7):
            if sg(m-5,k-2)<0:yield m,k
    yield from [(5,2),(0,5),(7,1),(2,4)]
def cases(L):
    seen=set()
    for p,q in [(0,0),(0,1),(1,1)]:
        if (sum(L)%2) and (p or q):continue  # reflections give all four parity classes
        for X in enumerate_sets(L,p,q):
            Y=canon(X,L)
            if Y not in seen:
                seen.add(Y)
                yield Y
def coverage():
    # m + k sqrt(3) < 4 + 3 sqrt(3) < 10 and k >= 1
    assert sg(4-10,3)<0 and sg(4,3-6)<0
    J=[(m,k) for m in range(10) for k in range(1,6) if sg(m-4,k-3)<0]
    assert sorted(levels())==sorted(J)
    assert sg(4-5,3-2)>0
    assert 1<<27 > interval((4,3))[1]

def matrix(X,L):
    n=len(X);rows=[];tags=[]
    for i,j in combinations(range(n),2):
        g=gap(X[i],X[j]);assert g>=0
        if g:continue
        a,b=ints[direction(X[j],X[i])]
        v=[0]*(2*n);v[2*i:2*i+2]=a,b;v[2*j:2*j+2]=-a,-b
        rows.append(v);tags.append((i,j))
    for i,P in enumerate(X):
        for d in bits(walls(P,L)):
            a,b=ints[d];v=[0]*(2*n);v[2*i:2*i+2]=-a,-b
            rows.append(v);tags.append((i,))
    return rows,tags
def rank_bound(A):
    # Rank modulo a prime is a lower bound over Q.
    p=1000003;basis={}
    for v in A:
        for k in range(len(v)):
            a=v[k]%p
            if not a:continue
            if k not in basis:
                h=pow(a,-1,p)
                basis[k]=[(x*h)%p for x in v]
                break
            v=[(x-a*y)%p for x,y in zip(v,basis[k])]
    return len(basis)
def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))
def locked(X,L,h):
    A,E=matrix(X,L)
    assert len(h)==len(A) and min(h)>=0 and max(h)>0
    assert all(dot(h,col)==0 for col in zip(*A))
    J={v for t,e in zip(h,E) if t for v in e}
    assert rank_bound([r for r,t in zip(A,h) if t])==2*len(J)
def opened(X,L,h):
    A,E=matrix(X,L)
    v,w=h
    for r,e in zip(A,E):
        assert dot(r,v)>=0
        if len(e)==1:
            if dot(r,v)==0:assert dot(r,w)>=0
        else:
            i,j=e
            if v[2*i:2*i+2]==v[2*j:2*j+2]:assert dot(r,w)>0

# Bounds on total distance, in doubled coordinates times T.
T=10**7
B=isqrt(3*T*T)
def interval(u):
    a,b=u
    return (T*a+B*b+min(0,b),T*a+B*b+max(0,b))
def box(P):return interval(P[0])+interval(P[1])
def far(A,D):
    x=max(A[1]-D[0],D[1]-A[0])
    y=max(A[3]-D[2],D[3]-A[2])
    return x*x+y*y
def total(C):return sum(isqrt(far(A,D))+1 for A,D in combinations(C,2))
def thresholds(lb):
    result={}
    for i,P in enumerate(lb,17):
        assert len(P)==i and all(0<=a<=T and 0<=b<=T for a,b in P)
        d=[(a-x)**2+(b-y)**2 for (a,b),(x,y) in combinations(P,2)]
        # min d/T^2 > 7-4*sqrt(3)
        assert min(d)>7*T*T-4*T*B
        result[i]=sum(map(isqrt,d))*(4*T+2*B)//T
    return result
def isolated(X,L):
    # At these holes every direction has a row <= -sin(pi/12) on the unit circle.
    # Thus the open half-unit ball inside the original square contains no other admissible site.
    cand=set()
    for P in X:
        for x,y in dirs:
            Q=minus(P[0],x),minus(P[1],y)
            if all(sg(*u)>=0 and sg(*minus(L,u))>=0 for u in Q):cand.add(Q)
    H=[]
    for Q in sorted(cand):
        if any(gap(P,Q)<0 for P in X):continue
        f=walls(Q,L)
        for P in X:
            if gap(P,Q)==0:f|=1<<direction(Q,P)
        if not any(((f|(f<<12))>>i)&31==0 for i in range(12)):H.append(Q)
    return H
def cells(X,L,H,depth):
    A=list(map(box,X))
    R=list(map(box,H))
    top=interval(L)[1]
    def sub(x,y,w,d):
        if x>top or y>top:return
        W=(x,min(x+w,top),y,min(y+w,top))
        if any(far(P,W)<4*T*T for P in A):return
        if any(far(P,W)<T*T for P in R):return
        if d==0:
            assert far(W,W)<4*T*T
            yield W
        else:
            for i,j in product([0,w//2],repeat=2):yield from sub(x+i,y+j,w//2,d-1)
    return list(sub(0,0,1<<27,depth))
def fits(Y,C,bars):
    # Every possible set of other sites occupies a clique among these boxes.
    D=list(map(box,Y))
    def rec(n,v,Q):
        if n not in bars or v>=bars[n]:return False
        for i,(P,k) in enumerate(Q):
            R=[(A,z+isqrt(far(P,A))+1) for A,z in Q[i+1:] if far(P,A)>=4*T*T]
            if not rec(n+1,v+k,R):return False
        return True
    return rec(len(D),total(D),[(P,sum(isqrt(far(P,A))+1 for A in D)) for P in C if all(far(P,A)>=4*T*T for A in D)])
def addholes(X,L,H):
    for i in range(len(H)+1):
        for J in combinations(H,i):
            if all(gap(P,Q)>=0 for P,Q in combinations(J,2)):yield X+J
def score(X,L,h,bars):
    assert L in ((4,2),(5,2))
    H=isolated(X,L)
    C=cells(X,L,H,h[1])
    Y=list(addholes(X,L,H))
    assert len(Y)==len(h)-2
    for P,cert in zip(Y,h[2:]):
        if cert:locked(P,L,cert)
        else:assert fits(P,C,bars)
def main():
    data=json.loads(Path(__file__).with_name('NextAngles.json').read_text())
    def exact(v):return all(map(exact,v)) if type(v) is list else type(v) in (str,int)
    assert exact(data)
    coverage()
    lb,next_lb,D=data
    assert len(next_lb)==3
    extra={}
    m=5*T+2*B
    for i,P in enumerate(next_lb,23):
        assert len(P)==i and all(0<=a<=T and 0<=b<=T for a,b in P)
        d=[(a-x)**2+(b-y)**2 for (a,b),(x,y) in combinations(P,2)]
        # coordinate denominators T, unscaled spacing 2/(5+2 sqrt(3))
        assert min(d)*m*m>4*T**4
        extra[i]=sum(map(isqrt,d))*m//T
    bars=thresholds(lb)
    counts=Counter()
    I=iter(D)
    for L in levels():
        start=sum(counts.values())
        for X in cases(L):
            h=next(I)
            if h[0]=='rank':
                A,_=matrix(X,L)
                assert len(A)-rank_bound(A)<2
            elif h[0]=='open':opened(X,L,h[1:])
            elif h[0]=='lock':locked(X,L,h[1])
            else:
                assert h[0]=='score'
                score(X,L,h,extra if L==(5,2) else bars)
            counts[h[0]]+=1
        print("Level",L,"checked",sum(counts.values())-start)
    assert next(I,None) is None
    print("PASS",sum(counts.values()),dict(counts))
if __name__=='__main__':main()
