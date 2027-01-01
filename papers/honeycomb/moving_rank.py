"""Exact finite checks for MovingRank and GateRanks. Python 3.10+, no dependencies.

--walks enumerates multiset families of unit-speed paths. At collisions the
ordered ranks may be reassigned. --rows enumerates a simple three-valued
model of path heights and signs and all row cuts. --random uses rational
data, including multi-rank intercepts, switches, and tied endpoint marks.
These check finite identities and do not establish convergence or (C).
"""
from itertools import accumulate, combinations_with_replacement, product
from argparse import ArgumentParser
from fractions import Fraction as F
from random import Random
from collections import Counter
from time import monotonic

def check_paths(paths, positions, count):
    n=len(paths)
    T=len(paths[0])-1
    # Increasing rank, all masses one. This operation allows switching
    # which path supplies a given rank at any coincidence.
    Q=[tuple(sorted(z)) for z in zip(*paths)]
    assert all(abs(a-b)<=1 for x,y in zip(Q,Q[1:]) for a,b in zip(x,y))
    D=0
    if len(set(Q))<len(Q):count["repeated_sections"]+=1
    for x in set(Q[0]):
        for direction in (1,-1):
            end=x+direction*T
            if end not in Q[-1]:continue
            count['pairs']+=1
            first=Q[0];last=Q[-1]
            if direction==1:
                lower=sum(v>x for v in first)
                upper=sum(v>=end for v in last)
            else:
                lower=sum(v<x for v in first)
                upper=sum(v<=end for v in last)
            w=max(upper-lower,0)
            matching=[j for j in range(n) if first[j]==x and last[j]==end]
            assert len(matching)==w
            if w==0:count["mismatch"]+=1
            for j in matching:
                assert all(Q[i][j]==x+i*direction for i in range(T+1))
            if direction==1:
                full=[(sum(v>x+i for v in row),sum(v>=x+i for v in row))
                      for i,row in enumerate(Q)]
            else:
                full=[(sum(v<x-i for v in row),sum(v<=x-i for v in row))
                      for i,row in enumerate(Q)]
            assert all(b<=a and d<=c for (a,c),(b,d) in zip(full,full[1:]))
            assert w==max(0,min(c for a,c in full)-max(a for a,c in full))
            D+=w
    assert D==sum(abs(a-b)==T for a,b in zip(Q[0],Q[-1]))
    w1=sum(abs(a-b) for a,b in zip(Q[0],Q[-1]))
    assert T*D<=w1
    assert w1==sum(abs(sum(v<=x for v in Q[0])-sum(v<=x for v in Q[-1]))
                   for x in positions)
    if D:count["saturating"]+=1
    if D and not any(abs(p[0]-p[-1])==T for p in paths):
        raise AssertionError("extreme ordered displacement without any straight path")
    assert min(min(row) for row in Q)>=min(positions)
    count["families"]+=1

def walks(T,k,radius):
    # Cartesian paths, not sorted trajectories. All integral speeds are +/-1.
    base=[]
    for x in range(-radius,radius+1,2):
        for vel in product((-1,1),repeat=T):
            base.append(tuple(accumulate((x,)+vel)))
    z=range(-radius-T,radius+T+1)
    c=Counter()
    for paths in combinations_with_replacement(base,k):
        check_paths(paths,z,c)
        if c["families"]%100000==0:print("walks",dict(c),flush=True)
    print("PASS walks",T,k,radius,dict(c),flush=True)

def chord(h,eps,events,counts):
    # All arrows upward. S>=0 for each slanted step. The minimal v jump
    # enforcing the independent start bound v>=abs(h) makes the test harder.
    assert h[0]==0 and len(eps)==len(h)-1
    L=[0]
    loss=0
    v=0
    charged=0
    start_h=0
    start_v=0
    rhs=[]
    for j,(x,y,e) in enumerate(zip(h,h[1:],eps)):
        if events[j]:
            v+=events[j]
            charged+=2*abs(x)
            start_h=x
            start_v=v
        D=e*(y-x)
        dv=max(-D,abs(y)-v)
        # ChordSigns (2) on the WHOLE last segment, here relaxed to
        # the lower bound -abs(difference of marks). One edge at a
        # time would incorrectly admit 0,0,-1,0 with signs -,-,+.
        extra=start_v-abs(y-start_h)-v
        if extra>dv:counts["long_chord_binding"]+=1
        dv=max(dv,extra)
        loss+=dv+D
        v+=dv
        L.append(L[-1]+D)
        rhs.append(charged+2*max(y,0) if any(events[:j+1]) else 0)
    for j in range(1,len(h)):
        assert L[j]+h[j]-loss<=rhs[j-1],(h,eps,events,j,L,loss,rhs)
        counts["row_cuts"]+=1
        if not any(events[:j]):counts["no_prior_step"]+=1
        if L[j]+h[j]-loss>0:counts["needs_payment"]+=1
    counts["path_tests"]+=1

def rows(N):
    c=Counter()
    for hh in product((-1,0,1),repeat=N):
        for eps in product((-1,1),repeat=N):
            for ee in product((0,2),repeat=N-1):
                chord((0,)+hh, eps,(0,)+ee,c)
    print("PASS rows",N,dict(c),flush=True)

def random_checks(seed,trials):
    # Variables below use scale s=1. All choices use exact rational numbers.
    rng=Random(seed)
    count=Counter()
    def num(a=-11,b=11):
        return F(rng.randint(a,b),rng.randint(1,8))
    for it in range(trials):
        n=rng.randint(2,14)
        h=[F(0)]+[num() for i in range(n-1)]
        eta=[num(-1,1) for i in range(n+1)]
        w=[num(1,11) for i in range(n)]
        wp=[eta[k]-eta[k+1] for k in range(n)]
        R=num(2,13)
        Rp=-(1+eta[0])
        j=rng.randrange(n)
        theta=F(rng.randint(1,10),11)
        t=[1]*(j)+[theta]+[0]*(n-j-1)
        dtheta=-(Rp+sum(wp[:j])+theta*wp[j])/w[j]
        # Derivative of the weighted row-prefix sum at constant global rank.
        hp=[num() for k in range(n)]
        D=sum(t[k]*(h[k]*wp[k]+w[k]*hp[k]) for k in range(n))+h[j]*w[j]*dtheta
        tip=h[j]+sum(eta[k]*(h[k]-h[k-1]) for k in range(1,j+1))
        assert D==tip+sum(t[k]*w[k]*hp[k] for k in range(n))
        # Evaluate derivative independently with +/- rank-preserving changes.
        rank=R+sum(w[:j])+theta*w[j]
        def val(dl):
            edge=R+dl*Rp
            val=0
            for a,b,c,d in zip(w,wp,h,hp):
                width=a+b*dl
                val+=min(max(rank-edge,0),width)*(c+dl*d)
                edge+=width
            return val
        step=F(1,2**20)
        assert D==(val(step)-val(-step))/(2*step)
        count["derivatives"]+=1
        if j==0 or j+1==n:count["end_row"]+=1
        chord(h,eta[1:-1],(0,)+tuple(num(0,3) for k in range(n-2)),count)
        # Check RankTails feasibility for all rational rank cutoffs sampled.
        a,d=num(0,20),num(0,20)
        c=(a+d)*F(rng.randint(0,15),15)
        b=a+d-c
        e=max(0,a-c)+num(0,5)
        x=min(c,max(rank-R,0))
        u=max(x-d,0);v=x-u
        assert 0<=u<=a and 0<=v<=d and u<=e+x
        assert u<=min(a,max(rank-(R+d),0))
        count["stars"]+=1
        if (it+1)%50000==0:print("rational",it+1,dict(count),flush=True)
    print("PASS random",seed,trials,dict(count),flush=True)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not use -O.")
    p=ArgumentParser(description=__doc__)
    p.add_argument("--walks",type=int,default=3,help="duration in steps, 0 to omit")
    p.add_argument("--count",type=int,default=3,help="number of paths")
    p.add_argument("--radius",type=int,default=2,help="initial points -R,-R+2,...,R")
    p.add_argument("--rows",type=int,default=4,help="number of slanted gaps, 0 to omit")
    p.add_argument("--random",type=int,default=1000,help="rational tests")
    p.add_argument("--seed",type=int,default=730333)
    a=p.parse_args()
    assert min(a.walks,a.rows,a.radius,a.random)>=0 and a.count>=1
    tic=monotonic()
    if a.walks:walks(a.walks,a.count,a.radius)
    if a.rows:rows(a.rows)
    if a.random:random_checks(a.seed,a.random)
    print("elapsed",round(monotonic()-tic,2))
