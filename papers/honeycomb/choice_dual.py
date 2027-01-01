"""Independent finite dual certificates for SameSide, DoubleTurn and Choice.

Uses Grid and the arm generators of the bulk-jumps certificates only; no
routing code. The LP proposes multipliers. All signs and every coordinate
of the resulting identity are checked with rational arithmetic. Requires
NumPy and SciPy. Use from papers/honeycomb, or put the sibling certificates
on PYTHONPATH. A finite first-order test does not certify a continuum limit.
"""
from argparse import ArgumentParser
from pathlib import Path
import sys
import time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'bulk-jumps'/'certificates'))
import numpy as np
from fractions import Fraction
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from star_budget import Grid, forces
from outer_transfer import tree
from random import Random


def bill(a,d,first,second):
    n=a+d
    paid=set()
    for mask in (first,second):
        lo=n-len(mask)
        perm=sorted(range(lo,n),key=lambda i: mask[i-lo])
        before=sorted(range(a),key=paid.__contains__)+sorted(range(a,n),key=paid.__contains__)
        active={before[i] for j,i in enumerate(perm,lo) if mask[i-lo] or (i<a)!=(j<a)}
        paid|=active
    return tuple(sorted(paid))

def options(mode,a,d,e,A,B):
    """Bottom A,B groups stored in ascending order, ranks counted from right."""
    if mode=="direct":
        return {bill(a,d,B,A),bill(a,d,A,B)}
    I=[i for i,z in enumerate(reversed(A)) if z]
    J=[i for i,z in enumerate(reversed(B)) if z]
    if mode=="A-to-P" and J:return set()
    if mode=="B-to-P" and I:return set()
    if mode=="combined" and not (I and J):return set()
    out=set()
    for length,hi in [(a,a),(d,a+d)]:
        if max(I+J)>=length: continue
        if hi==a and J and max(J)>=e:continue
        if hi!=a and mode in ("A-to-P","B-to-P"):continue
        for first,second in [(I,J),(J,I)]:
            order=sorted(range(length),key=lambda i:i not in first)
            paid=set(first)|{order[j] for j in second}
            assert max(paid)<=max(I+J) and len(paid)<=len(I)+len(J)
            out.add(tuple(sorted(hi-1-i for i in paid)))
    return out

def setup(L):
    grid=Grid(L)
    r,c,v=zip(*((i,j,v) for i,row in enumerate(grid.rows) for j,v in row))
    grid.mat=coo_matrix((v,(r,c)),shape=(len(grid.rows),grid.n)).tocsr()
    grid.b=np.zeros(len(grid.rows))
    return grid

def tests(grid,arms,masks,mode):
    upA=sorted((k,y) for k,y in arms if k==1)
    upB=sorted((k,y) for k,y in arms if k==2)
    low=sorted(((k,y) for k,y in arms if k in (4,5)),key=lambda r:(r[0],-r[1]))
    a=sum(k==4 for k,y in arms)
    n=len(low)
    d=n-a
    c=len(upA)
    base=[0]*grid.n
    for k,y in arms:
        for j,v in grid.ray(k,y):base[j]+=v
    found=set()
    for mask in masks:
        A,B=mask[:c],mask[c:]
        pairs=options(mode,a,d,sum(k==0 for k,y in arms),A,B)
        for L in pairs:
            assert len(L)<=2*sum(mask)
            obj=base[:]
            for i,(k,y) in enumerate(upA+upB):
                if mask[i]:
                    for j,v in grid.side(k,-1)+grid.ray(k,y,-1):obj[j]+=v
            for i in L:
                k,y=low[i]
                for j,v in grid.side(k,1)+grid.ray(k,y,-1):obj[j]+=v
            key=tuple(obj)
            if key in found: continue
            found.add(key)
            lp=linprog(obj,A_ub=grid.mat,b_ub=grid.b,bounds=(None,None),method='highs')
            if not lp.success:
                print("INCONCLUSIVE",mode,arms,A,B,L,low,lp.message)
                raise ArithmeticError("check LP status before interpreting")
            res=obj[:]
            for row,mu in zip(grid.rows,lp.ineqlin.marginals):
                if not mu:continue
                f=Fraction(float(mu)).limit_denominator(10**6)
                assert f<=0
                for j,v in row:res[j]-=v*f
            assert not any(res)
            yield ('n',int(bool(any(A) and any(B))),int(len(L)>sum(mask)),int(len(L)<sum(mask)),int(len(pairs)==2),int(any(B) and list(B)!=sorted(B)),int(len(set(k for k,t in arms))==6))

def run(seed,trials,mode,bound=4):
    rng=Random(seed)
    start=time.monotonic()
    count=[0]*7
    for L in range(1,bound+1):
        grid=setup(L)
        for it in range(trials):
            data=tree(L,rng,1,it//2%2) if not it%2 else forces(L,rng)
            rot=rng.randrange(6)
            arms=[((k+rot)%6,t) for k,t in data]
            arms.sort()
            if not any(k==0 for k,t in arms):continue
            n=sum(k in (1,2) for k,t in arms)
            if n==0:continue
            if n<=5:
                masks=[tuple(bool((m>>j)&1) for j in range(n)) for m in range(1,1<<n)]
            else:
                masks=[tuple(rng.choices((0,1),k=n)) for i in range(14)]
                masks=[k for k in masks if any(k)]
            for values in tests(grid,arms,masks,mode):
                count[0]+=1
                for i,z in enumerate(values[1:],1):count[i]+=z
            if it%100==0:print("step",L,it,count,round(time.monotonic()-start,2),flush=True)
        print('done size',L,count,round(time.monotonic()-start,2),flush=True)
    print('DONE',seed,trials,mode,bound,count,round(time.monotonic()-start,2))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Do not run with -O.")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--trials",type=int,default=30)
    parser.add_argument("--seed",type=int,default=8039)
    parser.add_argument("--radius",type=int,default=2)
    parser.add_argument("--mode",choices=["direct","A-to-P","B-to-P","combined","choice"],default="choice")
    args=parser.parse_args()
    print("counts: checked, both outlets, more inputs, fewer inputs, two alternatives, non-final B, six arms")
    run(args.seed,args.trials,args.mode,args.radius)
