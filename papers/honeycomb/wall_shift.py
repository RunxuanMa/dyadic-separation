"""Finite wall tests. Generate integer force networks directly in a half-plane,
read them in two orientations, and check wall clearance after reattachment.
Depends only on same_side.py in the same directory. Python 3.10+.
"""
from collections import Counter,defaultdict
from itertools import product
from random import Random
from argparse import ArgumentParser
from time import monotonic

from same_side import Net, move_block, descending, ordered, both, move_b, split, stable

# Physical coordinates (s,t)=(2*x,2*y/sqrt(3)). Unit forces directed away
# from the wall advance by H=(2,0), A=(1,1) and -B=(1,-1).
dirs=((2,0),(1,1),(1,-1))

def generate(rng,units,width,extent,odd=False):
    supply=sorted(2*rng.randint(-extent,extent)+int(odd and not rng.randrange(3))
                  for _ in range(units))
    layers=defaultdict(lambda: defaultdict(Counter))
    for t in supply:layers[t%2][t][0]+=1
    edges=[]
    mixing=0
    for s in range(width):
        for t,data in sorted(layers[s].items()):
            h,a,d=(data[k] for k in range(3))
            out_h=rng.randint(0,h+min(a,d))
            if out_h>h: mixing+=1
            for k,num in enumerate((out_h,h+a-out_h,h+d-out_h)):
                if not num:continue
                ds,dt=dirs[k]
                layers[s+ds][t+dt][k]+=num
                edges.append((s,t,k,num))
        del layers[s]
    tails=[(s,t,k,num) for s,layer in layers.items()
           for t,counts in layer.items() for k,num in counts.items() if num]
    return supply,edges,tails,mixing

def read(data,rotate):
    supply,edges,tails,_=data
    L=3+max([abs(t) for t in supply]+[s+abs(t) for s,t,_,_ in tails])
    rows=defaultdict(list)
    def entry(s,t,k,num,tail=False):
        assert (s+t)%2==0
        p,q=(s-t)//2,(s+t)//2
        if rotate:
            if k==2:return
            first,height,v=q,p,int(k==0)
        else:
            if k==0:return
            first,height,v=(t,q,1) if k==1 else (t-1,q,0)
        indices=([first] if not tail else
                 range(first,L+1) if k!=2 else range(-L,first+1))
        for j in indices:
            rows[j].extend([(height+v*(j-first),v)]*num)
    for edge in edges:entry(*edge)
    for edge in tails:entry(*edge,True)
    if rotate:
        for t in supply:
            for j in range(-L,(t+t%2)//2):
                rows[j].append((j-t,1))
    n=len(rows[-L])
    h=[[] for _ in range(n+1)]
    old=None
    left=Counter() if rotate else Counter(supply)
    for j in range(-L,L+1):
        current=sorted(rows[j])
        assert len(current)==n
        if old is not None:
            d=left[j]
            h[0].extend([j]*d)
            for i,((x,v),(y,u)) in enumerate(zip(old,current),1):
                assert x+v==y
                d+=v-u
                assert d>=0
                h[i].extend([j]*d)
        old=current
    top=[y-L*v for y,v in old]
    b=sum(1-v for y,v in old)
    net=Net(top,b,[a[::-1] for a in h])
    net.validate()
    expected=descending((s+t)//2 if rotate else t
                       for s,t,k,num in tails if k==(2 if rotate else 0)
                       for _ in range(num))
    assert net.h[-1]==expected
    if rotate:
        assert net.low()==[(1,-t) for t in reversed(supply)]
    else:
        assert b==0 and all(v==0 for v,z in net.low())
    return net

def check_vertical(old,new):
    # All left ends still reach exactly the same allowed wall/half-step sites.
    pts={0}|{v for net in (old,new) for u in net.h for v in u}
    for t in pts:
        before,after=old.q(t),new.q(t)
        assert all(a>=b and 2*b>=t for a,b in zip(after,before))

def check_rotated(net):
    # Before the appropriate wall crossing, the path is still a straight
    # incoming extension with zero horizontal force in its left and right gaps.
    assert not net.h[0]
    for i,(v,p) in enumerate(net.low()):
        assert v==1
        enter=-(p//2)
        for row in net.h[i:i+2]:
            assert not row or row[-1]>=enter
        assert net.q(enter)[i]==p+enter
        assert net.q(enter)[i]+enter==p%2
    for j,row in enumerate(net.h):
        if j:
            for t in set(row): assert net.q(t)[j-1]+t>=0

def run(args):
    rng=Random(args.seed)
    count=Counter()
    start=monotonic()
    for trial in range(args.trials):
        data=generate(rng,rng.randint(1,args.max_units),rng.randint(2,args.width),
                      rng.randint(1,args.extent),trial%2)
        count["networks"]+=1
        count["has_mergers"]+=int(data[3]>0)
        count["odd_inlets"]+=int(any(t%2 for t in data[0]))
        for rotate in (0,1):
            old=read(data,rotate)
            if rotate:check_rotated(old)
            else:check_vertical(old,old)
            if rotate and old.b:
                # In this chart B-hat is the upward ray and A-hat horizontal.
                # Test the entire marked set, including non-suffixes.
                n=len(old.z)
                choices=(product((0,1),repeat=n) if n<=args.all_up_to else
                         [rng.choices((0,1),k=n) for _ in range(6)])
                U0,V0=split(old)
                for mask in choices:
                    if not any(mask[:old.b]):continue
                    tmp,K=move_b(old,mask[:old.b],True)
                    check_rotated(tmp)
                    U1,V1=split(tmp)
                    for p,q in zip(U0.p,U1.p):
                        assert p[0]==q[0]
                    if U0.q:
                        assert all(y>=x for x,y in zip(U0.q[0],U1.q[0]))
                    if any(mask[old.b:]):
                        tmp=move_block(tmp,mask[old.b:],10*tmp.size(),False,True)
                        check_rotated(tmp)
                        count['both_axes']+=1
                    else:count['slanted_only']+=1
                    if not ordered(mask[:old.b]): count['non_suffix_B']+=1
                    assert sorted(z%2 for _,z in old.low())==sorted(z%2 for _,z in tmp.low())
            n=len(old.z)-old.b
            if not n:continue
            K=10*old.size()
            masks=(product((0,1),repeat=n) if n<=args.all_up_to else
                   [rng.choices((0,1),k=n) for _ in range(6)])
            for mask in masks:
                if not any(mask):continue
                moved=move_block(old,mask,K,False,True)
                if rotate:
                    check_rotated(moved)
                    for p,q in zip(sorted(p%2 for v,p in old.low()),
                                   sorted(p%2 for v,p in moved.low())):
                        assert p==q
                else:check_vertical(old,moved)
                count['horizontal' if rotate else 'vertical']+=1
                if not ordered(mask):count['non_suffix']+=1
        if (trial+1)%1000==0:print(dict(count),round(monotonic()-start,2),flush=True)
    print("PASS",dict(count),round(monotonic()-start,2))

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not use -O.")
    p=ArgumentParser(description=__doc__)
    p.add_argument('--trials',type=int,default=480)
    p.add_argument('--seed',type=int,default=93107)
    p.add_argument('--max-units',type=int,default=9)
    p.add_argument('--width',type=int,default=13)
    p.add_argument('--extent',type=int,default=3)
    p.add_argument('--all-up-to',type=int,default=4)
    run(p.parse_args())
