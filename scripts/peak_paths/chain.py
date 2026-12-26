"""Integer path optimization for the reflected three- and four-site chains.

Each state consists of cumulative masses at one integer offset. The proof
that its vertex grid suffices, including the unbounded tails, is in
papers/paths/Endpoint.md. No optimization library is needed for replay.
"""
from itertools import product
from math import isqrt
from pathlib import Path
import json
from geometry import Z, W, E, L, T0, Q, Khi, glo

if not __debug__:
    raise SystemExit("Run without -O.")

UNIT = 10**12  # integrated weights, normalized by K
MASS = 400
PATH = Path(__file__).with_name("chain.json")


def cases():
    # Entries are (offset, coordinate, lower bound, upper bound).
    # The first three coordinates of a four-chain are U,V,W in the note.
    yield 3, 42, []
    yield 4, 38, [(-1,3,0,25), (-3,0,0,100)]
    yield 4, 38, [(-1,3,0,25), (-3,0,100,400), (-2,1,0,100)]
    for a,b,n in [(0,200,40),(200,300,60),(300,364,116)]:
        window=[(-1,2,a,b),(-1,3,25,400)]
        if a==300:
            yield 4,n,window+[(-4,2,0,200)]
            yield 4,n,window+[(-4,2,200,400)]
        else:
            if a:
                yield 4,n,window+[(-3,2,200,400)]
                window=window+[(-3,2,0,200)]
            yield 4,n,window+[(-4,0,0,100)]
            yield 4,n,window+[(-4,0,100,400)]


def system(r,n):
    base=T0 if r==4 else -Z
    def orbit(j):
        return (base+j*Z)%W
    sites=[orbit(i) for i in range(r)]+([] if r==4 else [W//2])
    cuts=sorted({orbit(i) for i in range(-9,13)} |
                {p for x in sites for p in (x,(x-Z)%W)})
    cells=[]
    for i,a in enumerate(cuts):
        length=(cuts[(i+1)%len(cuts)]-a)%W
        assert length%2==0 and length*1000>W
        labels=[x for x in sites if (x-a-length//2)%W<Z]
        assert 1<=len(labels)<=2
        if len(labels)==1:
            cells.append((a,length,labels[0]))
    points=[orbit(i) for i in range(-n,0)]
    # At a site or an endpoint admitting two closed hits, relax the link.
    links=[sum((x-y)%W<=Z for x in sites)>=2 or y in sites
           or (y+Z)%W in sites for y in points]
    assert not any(a and b for a,b in zip(links,links[1:]))
    return sites,cuts,cells,points,links


def overlap(x,a,d):
    return sum(max(0,min(a+d,x+j*W)-max(a,x+j*W-Z)) for j in (-1,0,1,2))


def validate(r,n,weights):
    sites,cuts,cells,points,links=system(r,n)
    assert len(weights)==len(cells)
    assert all(type(v)==int and abs(v)<20*UNIT for v in weights)
    for x in sites:
        assert sum(v for v,(_,_,s) in zip(weights,cells) if x==s)==UNIT
    for v,(_,d,_) in zip(weights,cells):
        assert v*Khi*W<=UNIT*glo*(d-10**15)
    def kernel(x):
        lo=hi=-UNIT
        x%=W
        for v,(a,d,_) in zip(weights,cells):
            ov=overlap(x,a,d)
            assert 0<=ov<=d
            if ov==d:
                lo+=v
                hi+=v
            elif ov>0:
                f=v*ov//d
                lo+=f-1
                hi+=f+2
        return lo,hi
    assert all(kernel(x)==(0,0) for x in sites)
    for a in cuts:
        for x in (a,a+Z,a-Z):
            assert kernel(x)[0]>=0
            assert kernel(x)[1]+kernel(x+Z)[1]<=UNIT
    coeff=[tuple(a+b for a,b in zip(kernel(x),kernel(-x))) for x in points]
    return links,coeff


def optimize(r,n,box,links,coeff,tail,unique=None):
    # Signed sum constraints only complement a variable about MASS/2.
    grid=sorted({0,MASS//2,MASS} |
                {v for _,_,a,b in box for v in (a,b,MASS-a,MASS-b)})
    size=len(grid)
    dim=size**r
    def loc(seq):
        return sum(x*size**i for i,x in enumerate(seq))
    states=[]
    for inds in product(range(size),repeat=r):
        v=[grid[i] for i in inds]
        if v[-1]>v[-2]:
            continue
        if r==3 and max(v[:-1])>MASS//2:
            continue
        if r==4 and sum(sorted(v[:-1])[-2:])>MASS:
            continue
        raw=sum(x*x for x in v)-sum(a*b for a,b in zip(v,v[1:]))-v[-1]*MASS
        low=tuple(min(a,b) for a,b in zip(inds,inds[1:]))+inds[-1:]
        states.append((v,loc(inds),loc(low),raw,tail*sum(x*x for x in v[:-1])))
    # For each current state the predecessors are a coordinatewise box.
    # Evaluate all these maxima together by r one-coordinate passes.
    missing=-10**95
    for j in range(n):
        if j:
            for i in range(r):
                d=size**i
                for p in range(d,dim):
                    if (p//d)%size and work[p-d]>work[p]:
                        work[p]=work[p-d]
        bounds=[(t,a,b) for u,t,a,b in box if u==j-n]
        row=[missing]*dim
        for v,p,q,raw,start in states:
            if any(v[t]<a or v[t]>b for t,a,b in bounds):
                continue
            prev=start if not j else work[p if links[j-1] else q]
            if prev==missing:
                continue
            row[p]=prev+raw*coeff[j][raw>0]
            if unique is not None and v!=unique[j]:
                row[p]+=1
        work=row
    return max(work)


def corner():
    # The short corner calculation in Q(sqrt(3)). The scale is 12/K.
    # C[-4] = 2K-4D, C[-3] = C[-2] = C[-1] = 2D/3.
    # The assignment below includes the missing-tail bound at row -4.
    V=10**40
    s=isqrt(3*V*V)
    first=-192*V+120*s
    rest=36*V-20*s
    target=27*V-15*s
    box=[(-1,3,0,25),(-3,0,100,400),(-2,1,100,400)]
    coeff=[(x,x) for x in (first,rest,rest,rest)]
    unique=[[0,0,0,0],[200,0,0,0],[200,200,0,0],[200,200,200,0]]
    assert not any(system(4,4)[-1][:-1])
    assert optimize(4,4,box,[False]*4,coeff,24*V,unique)==target*MASS**2
    # At the two return times the four displayed coefficients follow
    # from the row costs, written in order -4,-3,-2,-1.
    x=T0
    high=sorted({(x-Z)%W,(x+3*Z)%W})
    pts=[(x+j*Z)%W for j in range(-4,0)]
    base=high[0]
    cuts={base,high[1]}
    for p in high+[x,(x+Z)%W,(x+2*Z)%W]+pts+[(-q)%W for q in pts]:
        cuts.update((p-j*Z)%W for j in range(12))
    vertices=sorted(m for m in cuts if base<=m<=high[1])
    lengths={7:0,11:0}
    for a,b in zip(vertices,vertices[1:]):
        m=(a+b)//2
        d=next(j for j in range(1,12) if base<=(m+j*Z)%W<=high[1])
        lengths[d]+=b-a
        costs=[]
        for i in range(1,d-3):
            costs.append(tuple(sum((p-m-i*Z)%W<E for p in (q,-q)) for q in pts))
        if d==11:
            assert costs==[(0,0,0,1),(0,0,1,0),(0,1,0,0),(2,0,0,0),
                           (0,1,0,0),(0,0,1,0),(0,0,0,1)]
    assert lengths[11]==L-E and 7*lengths[7]+11*lengths[11]==W


if __name__=='__main__':
    data=json.loads(PATH.read_text())
    todo=list(cases())
    assert len(todo)==len(data)==10
    for (r,n,box),weights in zip(todo,data):
        links,coeff=validate(r,n,weights)
        result=optimize(r,n,box,links,coeff,2*UNIT)
        assert result*1000<84*UNIT*MASS**2
    corner()
    print('Passed 10 strict chain tests and the unique extremal four-row test')
