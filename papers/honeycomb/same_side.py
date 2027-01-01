"""Exact arithmetic for the two-block reattachment. Python 3.10+, no packages.

A profile has a list of top labels z, with b zero-speed B's followed by
the unit-speed A's. h[i] lists (in decreasing order, with multiplicities)
the times at which horizontal force crosses gap i, including the two
boundary gaps. q_i(t)=z_i+v_i*t+F(h[i-1],t)-F(h[i],t), indices from 1.
F(S,t)=sum(max(0,r-t) for r in S). Coincident paths are allowed.
Use python3 -B same_side.py --help. Do not run with -O.
"""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from itertools import product
from random import Random
import time

def descending(xs):
    return sorted(xs,reverse=True)

def pos(xs,t):
    return sum(r-t for r in xs if r>t)

def ordered(a):
    return all(x<=y for x,y in zip(a,a[1:]))

@dataclass
class Net:
    z:list
    b:int
    h:list

    def low(self):
        # velocity and intercept measured towards the top
        return [(int(i>=self.b)-len(u)+len(v), z+sum(u)-sum(v))
                for i,(z,u,v) in enumerate(zip(self.z,self.h,self.h[1:]))]

    def q(self,t):
        f=[pos(row,t) for row in self.h]
        return [z+(t if i>=self.b else 0)+f[i]-f[i+1] for i,z in enumerate(self.z)]

    def size(self):
        return max([1]+[abs(z) for z in self.z]+[abs(z) for v,z in self.low()]
                   +[abs(t) for row in self.h for t in row])

    def validate(self):
        # Every possible slope change is an event time. Comparing the
        # values at all such times and at infinity suffices for all t.
        n=len(self.z)
        assert 0<=self.b<=n and len(self.h)==n+1
        assert ordered(self.z[:self.b]) and ordered(self.z[self.b:])
        lo=self.low()
        assert ordered([(-v,z) for v,z in lo]), (lo,self)
        assert all(v in (0,1) for v,z in lo)
        times=set()
        for u in self.h:
            assert u==descending(u)
            times.update(u)
        if not times: times.add(0)
        ts=sorted(times|{min(times)-1,max(times)+1})
        q0=self.q(ts[0])
        assert q0==[v*ts[0]+z for v,z in lo] and ordered(q0)
        for t0,t in zip(ts,ts[1:]):
            q=self.q(t)
            assert ordered(q), (self,t,q)
            assert all(v-u in (0,t-t0) for u,v in zip(q0,q))
            q0=q
        assert q0==[z+(ts[-1] if i>=self.b else 0) for i,z in enumerate(self.z)]

def draw(rng,n,L):
    # Independent generator: assign velocities freely, then choose the
    # smallest nonnegative boundary force plus optional through-lines.
    units=[(rng.randint(-L,L),rng.randrange(2)) for _ in range(n)]
    original=sorted(((v,z) for z,v in units),key=lambda pair:(-pair[0],pair[1]))
    # At t=-L, q is between -2L and L. By t=L, q is in [-2L,3L],
    # so the last free crossing can occur as late as t=6L.
    h=[[] for _ in range(n+1)]
    for t in range(-3*L,6*L+2):
        before=sorted((z+t*v,-v) for z,v in units)
        after=sorted((q, rng.randrange(2) if abs(t)<=L and not rng.randrange(3)
                      else -nv) for q,nv in before)
        reactions=[0]
        for (p,nv),(q,v) in zip(before,after):
            assert p==q
            reactions.append(reactions[-1]-nv-v)
        extra=int(abs(t)<=L and not rng.randrange(8))
        offset=extra-min(reactions)
        for k,r in enumerate(reactions):
            h[k].extend([t]*(r+offset))
        units=[(q-t*v,v) for q,v in after]
    top=sorted((v,z) for z,v in units)
    net=Net([z for v,z in top],sum(1-v for v,z in top),[r[::-1] for r in h])
    assert net.low()==original
    net.validate()
    return net

def reflect(left,mid,right,v,K):
    # Bender-Knuth reflection of one list of horizontal event times.
    # v is common terminal speed. The lower end -K is used only for
    # a mixed pair of incoming slopes. Indices here start at 0.
    if v==1: left,right=right,left
    out=[]
    for k,t in enumerate(mid):
        l=max(left[k] if k<len(left) else -K,
              right[k+1] if k+1<len(right) else -K)
        u=right[k] if k==0 else min(left[k-1],right[k])
        assert l<=t<=u
        out.append(l+u-t)
    assert out==descending(out)
    return out

def stable(mask):
    return sorted(range(len(mask)),key=mask.__getitem__)

def expected(low,mask,K,D):
    # Independent endpoint formula, including split inputs.
    n=len(low)
    a=sum(v for v,z in low)
    order=list(range(n-len(mask)))+[n-len(mask)+i for i in stable(mask)]
    colors=[0]*(n-len(mask))+list(mask)
    new=[]
    for j,i in enumerate(order):
        v,z=low[i]
        new.append((int(j<a),z+D*colors[i]+K*(int(j<a)-v)))
    return new

def move_block(net,mask,K,pre=False,slow=False):
    # pre=True uses all-B upper ends. Otherwise process the last A block.
    v=0 if pre else 1
    n=len(net.z)
    m=len(mask)
    start=n-m
    assert (pre and m==net.b==n) or (not pre and start==net.b)
    assert K>=10*net.size()
    h=net.h[:]
    z=net.z[:]
    order=stable(mask)
    for j,k in enumerate(order):
        if mask[k]: break
        # At this stage, the next black still has its original index k.
        for i in range(start+k,start+j,-1):
            x,y=h[i-1],h[i+1]
            u=h[i]
            h[i]=reflect(x,u,y,v,K)
            if slow:
                corners=sorted(set(x+y+u+h[i]+[-K]))
                for t in corners:
                    a=pos(x,t)+pos(y,t)
                    b=pos(u,t)+pos(h[i],t)
                    assert a>=b
                    if t in x or t in y or t==-K: assert a==b
            z[i-1],z[i]=z[i],z[i-1]
    D=4*K
    out=Net(net.z[:start]+[net.z[start+k]+D*mask[k] for k in order],net.b,h)
    assert out.z==[z[i]+(D if i>=n-sum(mask) else 0) for i in range(n)]
    out.validate()
    assert out.low()==expected(net.low(),mask,K,D)
    assert out.h[0]==net.h[0] and out.h[-1]==net.h[-1]
    if pre and n and h[0]==[]:
        for j,k in enumerate(order):
            if not mask[k] and h[j+1]:
                assert h[j+1][0]<=net.h[k+1][0]
    return out

@dataclass
class Rectangle:
    # 0-based. p[i] on A tracks and q[j] on B tracks. The paired cell
    # (i,j) has time q[j][i]-p[i][j]=q[j][i+1]-p[i][j+1].
    p:list
    q:list

    def check(self):
        for i,row in enumerate(self.p):
            for j,col in enumerate(self.q):
                assert row[j+1]-row[j]==col[i+1]-col[i]>=0
                if i: assert self.p[i-1][j+1]<=row[j]
                if j: assert self.q[j-1][i+1]<=col[i]

    def net(self):
        c,m=len(self.p),len(self.q)
        h=[[] for _ in range(c+m+1)]
        for i,row in enumerate(self.p):
            for j,col in enumerate(self.q):
                h[i+j+1].append(col[i]-row[j])
        for u in h: assert u==descending(u)
        return Net([col[0] for col in self.q]+[row[-1] for row in self.p],m,h)

    def move(self,mask,D):
        p=[row[:] for row in self.p]
        q=[col[:] for col in self.q]
        c,m=len(p),len(q)
        order=stable(mask)
        for j,k in enumerate(order):
            if mask[k]: break
            for r in range(k,j,-1):
                left,right=q[r-1:r+1]
                delta=[0]+[max(0,p[i-1][r+1]-p[i][r-1]) for i in range(1,c)]+[0]
                for i,row in enumerate(p):
                    row[r]=row[r-1]+row[r+1]-row[r]+delta[i]-delta[i+1]
                    assert row[r-1]<=row[r]<=row[r+1]
                q[r-1]=[x-d for x,d in zip(right,delta)]
                q[r]=[x+d for x,d in zip(left,delta)]
        for j,k in enumerate(order):
            if mask[k]:
                q[j]=[x+D for x in q[j]]
            elif c:
                assert p[-1][j+1]<=self.p[-1][k+1]
            for r in (0,c):
                assert q[j][r]==self.q[k][r]+D*mask[k]
        out=Rectangle(p,q)
        out.check()
        return out

def cap(net,F):
    ts=sorted(net.h[0])
    return Net([t-F for t in ts]+net.z,net.b+len(ts),
               [ts[:i][::-1] for i in range(len(ts))]+net.h)

def uncap(net,w,F):
    assert len(net.h[w])==w
    ts=[z+F for z in net.z[:w]]
    assert net.low()[:w]==[(1,-F)]*w
    assert all(net.h[i]==ts[:i][::-1] for i in range(w+1))
    return Net(net.z[w:],net.b-w,net.h[w:])

def split(full):
    assert full.h[0]==[]
    m=full.b
    c=len(full.z)-m
    # The first c rows of the rectangular completion. Recover times on
    # each antidiagonal from the largest elements of that gap's list.
    p=[[0]*(m+1) for _ in range(c)]
    q=[[z]+[0]*c for z in full.z[:m]]
    rem=[row[::-1] for row in full.h]
    for i,row in enumerate(p):
        row[m]=full.z[m+i]
        for j in reversed(range(m)):
            t=rem[i+j+1].pop()
            row[j]=q[j][i]-t
            q[j][i+1]=row[j+1]+t
    U=Rectangle(p,q)
    U.check()
    assert not any(rem[:c+1])
    V=Net([col[-1] for col in q],m,[u[::-1] for u in rem[c:]])
    V.validate()
    assert len(V.h[-1])==sum(v for v,z in V.low())
    assert glue(U,V)==full
    return U,V

def glue(U,V):
    u=U.net()
    u.validate()
    c,m=len(U.p),len(U.q)
    assert [col[-1] for col in U.q]==V.z
    if c:
        for j,col in enumerate(U.q):
            sigma=col[-1]-U.p[-1][j+1]
            if V.h[j+1]:
                assert V.h[j+1][0]<=sigma
            assert V.q(sigma)[j]==col[-1]
    h=u.h[:]
    for j,row in enumerate(V.h):
        if row and h[c+j]:
            assert h[c+j][-1]>=row[0]
        h[c+j]=h[c+j]+row
    combined=Net(u.z,u.b,h)
    combined.validate()
    assert combined.low()==u.low()[:c]+V.low()
    return combined

def move_b(net,mask,slow=False):
    assert len(mask)==net.b
    if not any(mask):return net,0
    F=10*net.size()
    K=100*F
    w=len(net.h[0])
    full=cap(net,F)
    full.validate()
    U,V=split(full)
    extended=[0]*w+list(mask)
    new_u=U.move(extended,4*K)
    new_v=move_block(V,extended,K,True,slow)
    out=uncap(glue(new_u,new_v),w,F)
    out.validate()
    assert out.low()==expected(net.low(),mask,K,4*K)
    assert out.h[0]==net.h[0] and out.h[-1]==net.h[-1]
    return out,K

def both(net,mask,reverse=False,slow=False):
    orig=net
    b=net.b
    for moveB in ([False,True] if reverse else [True,False]):
        current=mask[:b] if moveB else mask[b:]
        if not any(current):continue
        before=net
        if moveB:net,K=move_b(net,current,slow)
        else:
            K=10*net.size()
            net=move_block(net,current,K,False,slow)
        changed=[before.z[i]+4*K*mask[i] for i in range(len(mask)) if (i<b)==moveB]
        assert net.z==(sorted(changed)+before.z[b:] if moveB
                       else before.z[:b]+sorted(changed))
    net.validate()
    assert net.h[0]==orig.h[0] and net.h[-1]==orig.h[-1]
    old=Counter(orig.low())
    stay=Counter((v,z) for v,z in net.low() if abs(z)<=orig.size())
    assert not stay-old and all(z>=-orig.size() for v,z in net.low())
    assert len(net.z)-sum(stay.values())<=2*sum(mask)
    return net

def allruns(trials,seed,nmax,L,upto,slow):
    rng=Random(seed)
    counts=Counter()
    started=time.monotonic()
    for it in range(trials):
        source=draw(rng,rng.randint(1,nmax),rng.randint(1,L))
        n=len(source.z)
        b=source.b
        a=sum(v for v,z in source.low())
        masks=(product((0,1),repeat=n) if n<=upto else
               [rng.choices((0,1),k=n) for _ in range(4)])
        counts["originals"]+=1
        for mask in masks:
            if not any(mask):continue
            for reverse in (False,True) if any(mask[:b]) and any(mask[b:]) else (False,):
                try:
                    result=both(source,mask,reverse,slow)
                except Exception:
                    print("failure",it,source,mask,reverse,flush=True)
                    raise
                counts["surgeries"]+=1
                counts["six_arms"]+=int(all([a,n-a,b,n-b,len(source.h[0]),len(source.h[-1])]))
                counts["non_suffix_b"]+=int(list(mask[:b])!=sorted(mask[:b]))
                counts["both_axes"]+=int(any(mask[:b]) and any(mask[b:]))
                stay=sum(abs(z)<=source.size() for v,z in result.low())
                counts["extra_input"]+=int(stay+sum(mask)<n)
        if (it+1)%500==0:print(it+1,dict(counts),round(time.monotonic()-started,2),flush=True)
    print("PASS",dict(counts),round(time.monotonic()-started,2))

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not use -O.")
    args=ArgumentParser(description=__doc__)
    args.add_argument("--trials",type=int,default=320)
    args.add_argument("--seed",type=int,default=85093)
    args.add_argument("--nmax",type=int,default=9)
    args.add_argument("--radius",type=int,default=4)
    args.add_argument("--all-up-to",type=int,default=4)
    args.add_argument("--slow",action="store_true")
    a=args.parse_args()
    allruns(a.trials,a.seed,a.nmax,a.radius,a.all_up_to,a.slow)
