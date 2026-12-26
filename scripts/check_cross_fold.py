"""Exact stress certificate for CrossFold.md. Standard library only."""
# Each impulse is a wall velocity or an axial extension of value 1.
# Indices 14,...,19 stand for the last six indices on either axis.
# See CrossFold.md sections 3 and 4 for the inverse and interpolation.
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter

class Pol:
    # Laurent polynomial with coefficients a+b sqrt(3).
    def __init__(self,d):
        self.d={k:v for k,v in d.items() if v!=(0,0)}
    def __add__(self,o):
        if not isinstance(o,Pol): o=constant(o)
        w=self.d.copy()
        for i,(a,b) in o.d.items():
            c,d=w.get(i,(0,0))
            w[i]=a+c,b+d
        return Pol(w)
    __radd__=__add__
    def __neg__(self):
        return Pol({i:(-a,-b) for i,(a,b) in self.d.items()})
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return -self+o
    def __mul__(self,o):
        if not isinstance(o,Pol):
            return Pol({i:(a*o,b*o) for i,(a,b) in self.d.items()})
        w={}
        for i,(a,b) in self.d.items():
            for j,(c,d) in o.d.items():
                e,f=w.get(i+j,(0,0))
                w[i+j]=(e+a*c+3*b*d,f+a*d+b*c)
        return Pol(w)
    __rmul__=__mul__
    def __truediv__(self,o):
        return self*F(1,o)
    def lead(self):
        n=min(self.d)
        return n,*self.d[n]

def constant(a):return Pol({0:(a,0)})

N=19
def forces(D):
    r=Pol({0:(0,1)})
    z=Pol({1:(1,0)})
    u=Pol({-1:(1,0)})
    m=(u+D*z-2)/4
    k=(u-D*z)*r/6
    P=D*z
    T=k+2+r
    W=r*T+P
    Q=T-r*P
    G=(T*W+P*Q)*(T*W-P*Q)
    K=m*k*P*Q-T*W
    assert K.lead()[0]==-2
    assert pos(*K.lead()[1:])
    # cnt counts indices of a given parity in [1, length-2] above a cutoff.
    @lru_cache(None)
    def val(a,i):
        M=(m,k)[a]
        return M+i-N if i>N//2 else constant(i)
    @lru_cache(None)
    def cnt(a,t,i=1):
        j=max(i,1)
        j+=(j-t)%2
        last=N-2-(N-2-t)%2
        if j>last:return constant(0)
        return (val(a,last)-val(a,j))/2+1
    @lru_cache(None)
    def tails(a,i):
        return sum(cnt(a,t,i+1)*cnt(1-a,1-t) for t in (0,1))
    C=tails(0,0)
    sh=(T+r*P)*T*W*G*K
    sw=(r*T-P)*T*W*G*K
    sr=r*(T*T+P*P)*W
    sl=2*r*(T*T+P*P)*T
    @lru_cache(None)
    def mixed(e,f,dh,dw):
        H=T*W-e*f*P*Q
        A=e*T*(W*dw-Q*f*dh)*H
        B=f*W*(T*dh+P*e*dw)*H
        return A,B
    def calc(kind,I,J):
        h,w,x,y=(kind==c for c in 'hwxy')
        def U(i,j):return int(x and I==i and J==j)*(1 if i==0 else -1)
        def V(i,j):return int(y and I==i and J==j)*(1 if j==0 else -1)
        # Mixed differences scaled by G. Contributions to sums of R and L
        # over selected diagonal cells are collected using parity counts.
        AA,BB={},{}
        rsum=lsum=constant(0)
        R=L=constant(0)
        dr=constant(0)
        for i,j in [(I,J),(I,J-1),(I-1,J)]:
            if not (0<=i<N and 0<=j<N):continue
            dh=(1 if J==j+1 else -1)*int(h and i==I)
            dw=(1 if I==i+1 else -1)*int(w and j==J)
            if dh==dw==0:continue
            A,B=mixed((-1)**i,(-1)**j,dh,dw)
            AA[i]=AA.get(i,0)+A
            BB[j]=BB.get(j,0)+B
            if j==0:dr+=B
            if 1<=i<=N-2:R+=A*cnt(1,1-i%2,j+1)
            if 1<=j<=N-2:L+=B*cnt(0,1-j%2,i+1-j%2)
        # Steps of the bottom row and left column, respectively.
        for i in set([I,I-2]+[a-a%2 for a in AA]):
            if not 0<=i<=N-2:continue
            top=N if i%2==0 else 0
            change=(-1)**i*(V(i,top)-V(i+2,top))*G
            if not i%2:change+=AA.get(i,0)-AA.get(i+1,0)
            rsum+=change*(m-1-val(0,i))
            R+=change*tails(0,i)
        for j in set([J,J-2]+[b-(1-b%2) for b in BB]):
            if not 0<=j<=N-2:continue
            right=N if j%2 else 0
            change=(-1)**j*(U(right,j)-U(right,j+2))*G
            if j%2:change+=BB.get(j,0)-BB.get(j+1,0)
            lsum+=change*(k-1-val(1,j))
            L+=change*tails(1,j)
        # Solve the two corner equations, then clear the positive
        # denominator 2*T*T*W*G*K from the negative sum of diagonal slacks
        # normalized by u.
        ft=T*((U(N,1)-U(0,0)-int(h and J==0))*G-dr)-P*rsum
        ew=W*((V(0,N)-V(1,0)-int(w and I==0))*G)+Q*lsum
        R=K*R+C*(T*ew+Q*k*ft)
        L=K*L+C*(-W*ft-P*m*ew)
        cnt_h=int(h and 1<=I<=N-2 and 1<=J<=N-2 and (I+J)%2==1)
        cnt_w=int(w and 1<=J<=N-2 and 1<=I-J%2<=N-2 and I%2==1)
        return sl*L-sr*R-sh*cnt_h-sw*cnt_w
    return calc
def faces():
    for kind in 'hwxy':
        for i in [0,1,2,3,4,5,14,15,16,17,18,19]:
            for j in [0,1,2,3,4,5,14,15,16,17,18,19]:
                if kind=='h' and i==N or kind=='w' and j==N:continue
                if kind=='x' and i!=N*(j%2) or kind=='y' and j!=N*(1-i%2):continue
                yield kind,i,j

def pos(a,b):
    if b>=0:return a>0 or 3*b*b>a*a
    return a>0 and a*a>3*b*b

def main():
    if not __debug__:
        raise RuntimeError('Run without -O so assertions are enabled.')
    checks=Counter()
    extras=0
    fc=[forces(D) for D in range(22,27)]
    for kind,i,j in faces():
        polys=[f(kind,i,j) for f in fc]
        e=polys[0].lead()[0]
        assert -11<=e<=-8 and all(min(p.d)==e for p in polys)
        checks[kind,e]+=1
        a,b,c=(p.d[e] for p in polys[:3])
        first=tuple(4*y-3*x-z for x,y,z in zip(a,b,c))
        second=tuple(x-2*y+z for x,y,z in zip(a,b,c))
        assert pos(*a)
        assert all(p==(0,0) or pos(*p) for p in (first,second))
        degree=2 if second!=(0,0) else int(first!=(0,0))
        # Degree of [z^j0] is at most 1+floor((j0+11)/2).
        # Higher terms have sufficient powers of z automatically.
        for j0 in range(e+1,-3):
            terms=[p.d.get(j0,(0,0)) for p in polys]
            for _ in range(j0-e+degree+1):
                terms=[(a-c,b-d) for (a,b),(c,d) in zip(terms[1:],terms)]
            if any(v!=(0,0) for v in terms):
                assert (kind,e,degree,j0)==('w',-9,0,-8)
                assert terms==[(F(1,27648),F(1,27648))]*3
                extras+=1
    assert extras==18 and sum(checks.values())==288
    print('288 positive weights and',extras,'positive quadratic corrections.')
    for kind in 'hwxy':
        print(kind, [checks[kind,i] for i in range(-11,-7)])
if __name__=='__main__':main()
