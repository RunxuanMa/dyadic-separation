"""Exact certificates for maximum pairwise Euclidean distance sums in a unit square.
Python 3.10+, standard library. Run python verify.py without -O.
All sqrt bounds use integer arithmetic. See the accompanying proof for reductions.
"""
from itertools import combinations, combinations_with_replacement as multisets
from math import isqrt
if not __debug__: raise RuntimeError("Run without -O")
Q=10**10
# Coordinates supplied as integers in units 1/D. D divides Q.
def distances(points,D,up):
    assert Q%D==0
    def f(p,q):
        v=((p[0]-q[0])**2+(p[1]-q[1])**2)*(Q//D)**2
        a=isqrt(v)
        return a+int(up and a*a<v)
    return [[f(p,q) for q in points] for p in points]
def score(m,ids):
    return sum(m[i][j] for i,j in combinations(ids,2))
corners=[(0,0),(20,0),(20,20),(0,20)]
def cut(e):
    return corners+[(e,0),(20-e,0),(20,e),(20,20-e),(20-e,20),(e,20),(0,20-e),(0,e)]
def small():
    for n,extra in [(5,[4]),(6,[4,8]),(7,[4,6,9]),(8,[4,6,8,10])]:
        target=score(distances(cut(10),20,False),[0,1,2,3]+extra)
        for e in ((6 if n==7 else 5),10):
            mat=distances(cut(e),20,True)
            scores=[score(mat,a+b) for k in range(4) for a in combinations(range(4),k)
                    for b in multisets(range(4,12),n-k)]
            print(n,e/20,len(scores),max(scores)/Q,'<',target/Q)
            assert max(scores)<target
# n=5, epsilon>1/2. h=sqrt(epsilon^2-1/4).
# In a crowded quadrant take a pair with opposite coordinate order,
# horizontal separation x >= vertical separation y (except in the coarse bound).
# P=(u,v+y), R=(u+x,v). u and v can be rounded to interval endpoints.
D=10000
H=D//2
C=[(0,0),(D,0),(D,D),(0,D)]
def vertices(h,case):
    k=h*11//10 if case==1 else h
    a=h//4 if case==2 else 0
    if case==0:
        choices=[(H,h),(h,H),(H,H)]
    else:
        choices=[(x,y) for x in (D//4,H) for y in (H+k-x,H-a)]
    boxes=C if case!=3 else [C[0],(D-h//2,0),(D,h//2),C[2],C[3]]
    for x,y in choices:
        for u in (0,H-x):
            for v in (a,H-y):
                yield [(u,v+y),(u+x,v)]+boxes
def check5():
    # Left tangent to target T(h)=4+2sqrt(2)+2|(.5,h)|+2|(.5,1-h)|.
    # T'(h)=2h/|(.5,h)|-2(1-h)/|(.5,1-h)|. Bound tangent value
    # at r via dot products divided by rounded-up lengths.
    def tangent(l,r):
        m=distances(C+[(H,l)],D,True)
        return score(distances(C,D,False),range(4))+sum(
          (2*(H*H+x*y)*(Q//D)**2)//m[j][4] for x,y,j in ((l,r,0),(D-l,D-r,2)))
    def upper(h,case):
        out=[]
        for pts in vertices(h,case):
            m=distances(pts,D,True)
            for rest in multisets(range(2,len(pts)),3):
                ids=(0,1)+rest
                val=score(m,ids)
                if h==0 and val>tangent(0,0):
                    # The only ties have the exact target multiset of squared lengths.
                    def squares(ps):
                        return sorted((a-c)**2+(b-d)**2 for (a,b),(c,d) in combinations(ps,2))
                    assert squares([pts[i] for i in ids])==squares(C+[(H,0)])
                out.append(val)
        return out
    for case in (0,1,2,3):
        if case: upper(0,case)
        lo,hi=(2000,5000) if case==0 else (0,2000)
        # In the first interval the left comparison at 0 uses
        # exact squared-length multisets for ties; elsewhere verify both ends.
        for l in range(lo,hi,20):
            r=l+20
            if l and max(upper(l,case))>tangent(l,l): raise ValueError((case,l))
            a=upper(r,case); b=tangent(l,r)
            if max(a)>b:
                raise ValueError((case,l,r))
        else: print('passed',case)
if __name__=="__main__":
    small()
    check5()
