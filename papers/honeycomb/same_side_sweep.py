"""Bounded enumeration for same_side.py. Check all masks in both orders.

For n unit vertical paths choose the multiset of lower (velocity,label)
from {0,1} x [-L,L] intersected with the integer lattice. At each time
from first through last, permit any outgoing velocities, sorting at ties.
Use the minimum external left force ensuring nonnegative horizontal gaps,
plus any integer from 0 through extra. Outside the interval allow only
straight crossings. Assumes -L<=first<=last<=L. Different presentations
of coincident paths are not counted separately.
"""
from itertools import combinations_with_replacement as multi, product
from collections import Counter
from argparse import ArgumentParser
import time
from same_side import Net, both, ordered, stable

def enumerate_nets(n,L,first,last,extra):
    types=[(v,z) for v in (1,0) for z in range(-L,L+1)]
    def extend(t,low,state,gaps):
        for s in range(t,6*L+2):
            pairs=sorted((z+s*v,-v) for v,z in state)
            if first<=s<=last:
                slopes=product((0,1),repeat=n)
            else:
                slopes=[tuple(v for q,v in sorted((q,-nv) for q,nv in pairs))]
            for vel in slopes:
                if any(pairs[i][0]==pairs[i-1][0] and vel[i]<vel[i-1]
                       for i in range(1,n)):continue
                h=[0]
                for (_,old),v in zip(pairs,vel): h.append(h[-1]-old-v)
                new=tuple((v,q-s*v) for v,(q,_) in zip(vel,pairs))
                if first<=s<=last:
                    for add in range(extra+1):
                        w=add-min(h)
                        columns=[xs+[s]*(r+w) for xs,r in zip(gaps,h)]
                        yield from extend(s+1,low,new,columns)
                else:
                    assert min(h)==0 and h[-1]==0
                    for old,r in zip(gaps,h):old.extend([s]*r)
                    state=new
            if first<=s<=last:return
        assert ordered(state)
        net=Net([z for v,z in state],sum(1-v for v,z in state),[x[::-1] for x in gaps])
        assert tuple(net.low())==low
        net.validate()
        yield net
    for low in multi(types,n):
        yield from extend(-3*L,low,low,[[] for _ in range(n+1)])

def ledger(net,mask,rev):
    n=len(net.z)
    a=sum(v for v,z in net.low())
    charged=set()
    pieces=[mask[:net.b],mask[net.b:]]
    for part in (pieces[::-1] if rev else pieces):
        idx=sorted(range(a),key=charged.__contains__)+sorted(range(a,n),key=charged.__contains__)
        left=n-len(part)
        for j,i in enumerate(stable(part)):
            if part[i] or (left+i<a)!=(left+j<a):charged.add(idx[left+i])
    return Counter(u for i,u in enumerate(net.low()) if i not in charged)

def sweep(n,L,first,last,extra,count_only):
    start=time.monotonic()
    counts=Counter()
    for ni,source in enumerate(enumerate_nets(n,L,first,last,extra),1):
        counts["nets"]+=1
        a=sum(v for v,z in source.low())
        six=(0<a<n and 0<source.b<n and source.h[0] and source.h[n])
        counts["six_arm_nets"]+=int(bool(six))
        if count_only:continue
        for mask in product((0,1),repeat=n):
            if not any(mask):continue
            counts["masks"]+=1
            b=source.b
            both_axes=any(mask[:b]) and any(mask[b:])
            if not ordered(mask[:b]): counts["non_suffix_b_masks"]+=1
            for rev in ([False,True] if both_axes else [False]):
                try:
                    new=both(source,mask,rev,True)
                    unchanged=Counter((v,z) for v,z in new.low() if abs(z)<=source.size())
                    assert unchanged==ledger(source,mask,rev)
                    counts["orders"]+=1
                except Exception:
                    print("first error",ni,source,mask,rev,flush=True)
                    raise
        if ni%5000==0: print(dict(counts),round(time.monotonic()-start,1),flush=True)
    print("PASS",n,L,first,last,extra,dict(counts),round(time.monotonic()-start,1))

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not use -O.")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--n",type=int,default=2)
    parser.add_argument("--radius",type=int,default=1)
    parser.add_argument("--first",type=int,default=-1)
    parser.add_argument("--last",type=int,default=1)
    parser.add_argument("--extra",type=int,default=1)
    parser.add_argument("--count-only",action='store_true')
    p=parser.parse_args()
    assert p.n>=1 and p.extra>=0 and -p.radius<=p.first<=p.last<=p.radius
    sweep(p.n,p.radius,p.first,p.last,p.extra,p.count_only)
