"""Exact rational regression for the one-vacancy opening construction.

Checks the contact inequalities for a finite parameter sample. The general
inequalities and asymptotic coefficient are proved in the accompanying note.
"""
from fractions import Fraction as Q
from itertools import product

def sites(m,a,b):
    return [(i,j) for i,j in product(range(m+1), repeat=2) if (i,j)!=(a,b)]

def contacts(P):
    S=set(P)
    for i,j in P:
        for q in [(i+1,j),(i,j+1)]:
            if q in S:
                yield (i,j),q

def finite_opening(m,a,b,eps):
    delta=eps*eps/(16*m)
    def u(i,c):
        if i<c: return eps*(1+Q(i,m))
        if i>c: return -eps*(1+Q(m-i,m))
        return Q(0)
    def v(i,c):
        if i<c: return delta*i
        if i>c: return -delta*(m-i)
        return Q(0)
    P=sites(m,a,b)
    out={(i,j):(Q(i)+ (u(i,a) if j==b else v(i,a)),
                Q(j)+ (u(j,b) if i==a else v(j,b))) for i,j in P}
    for p,x in out.items():
        assert all(0<=s<=m for s in x)
        assert sum((s-t)**2 for s,t in zip(x,p))<=9*eps*eps
    for p,q in contacts(P):
        assert sum((s-t)**2 for s,t in zip(out[p],out[q]))>=(1+delta)**2
    # Noncontacts start at distance >=sqrt(2); triangle inequality
    # gives sqrt(2)-6eps >1+delta. Compare the rational square.
    assert (1+delta+6*eps)**2<2
    return len(P)

def jet(m,a,b):
    t=Q(1,m)
    ca=Q(2 if 0<a<m else 1,2)
    cb=Q(2 if 0<b<m else 1,2)
    c=min(ca,cb)
    P=sites(m,a,b)
    def sign(i,j): return 1 if i<j else -1
    def w_full(i,j,cj):
        count=sum(1 for k in range(i) if k==j or k+1==j)
        return cj*i-Q(m,2)*count
    v={(i,j):(sign(i,a) if j==b else 0,sign(j,b) if i==a else 0)
       for i,j in P}
    w={(i,j):(c*(i if i<a else i-m) if j==b else w_full(i,a,ca),
              c*(j if j<b else j-m) if i==a else w_full(j,b,cb))
       for i,j in P}
    for p,q in contacts(P):
        axis=0 if q[0]>p[0] else 1
        other=1-axis
        assert v[p][axis]==v[q][axis]
        eta=v[q][other]-v[p][other]
        coef=w[q][axis]-w[p][axis]+Q(eta*eta,2)/t
        assert coef>=c
    for p in P:
        for k in range(2):
            if p[k]==0:
                assert v[p][k]>0 or (v[p][k]==0 and w[p][k]>=0)
            if p[k]==m:
                assert v[p][k]<0 or (v[p][k]==0 and w[p][k]<=0)
    return c

if __name__=='__main__':
    count=0
    for m in range(1,13):
        for a,b in product(range(m+1),repeat=2):
            finite_opening(m,a,b,Q(1,32))
            finite_opening(m,a,b,Q(1,100))
            c=jet(m,a,b)
            assert c==(Q(1) if 0<a<m and 0<b<m else Q(1,2))
            count+=1
    print(f"{count} vacancy positions: both finite openings and exact second-order coefficients passed.")
