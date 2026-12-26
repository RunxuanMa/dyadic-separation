"""Finite tower geometry for the four-atom path bound.

Lengths a+b*z, in units 1/40000, are encoded exactly by a*D+b*Z0.
The coefficients in this file are far smaller than 10**14. See the
proof supplement for the separation check for integer comparisons.
"""
from math import isqrt
from itertools import product

D = 2**160
Z0 = ((9*D+isqrt(3*D*D))//39) | 1
assert (39*(Z0-2)-9*D)**2 < 3*D*D < (39*(Z0+2)-9*D)**2
W = 40000*D
Z = 40000*Z0
E = 4*Z-W
L = W-3*Z
T0 = L//2
T1 = T0+W//10000
T2 = W//4-Z//2
N = 19
B = 2**26
# Strictly rounded down caps, upper bound on K and lower bound on Gamma.
# All decimals in the certificate checker are represented by integers.
Q = 10**12
s = isqrt(3*Q**2)
r = isqrt(2*Q**2)
Khi = W*Q//E+2
Klo = W*Q//E-2
glo = 39*Klo*Q//(2*(s+1))
ghi = 39*Khi*Q//(2*s)+1
assert Khi < 10*Q and 111*Q < glo < ghi < 112*Q

def bound(t):
    reduction = 2*min(t-T0,T1-T0)
    h = Klo-ghi*(L-E+reduction)//W-2
    assert 16*Q < h*10
    return h*(2*Q-r-1)**2//(Q*Q)

def roots(lo,hi,d,den):
    return [(p*W+q*Z)//den for p in range(-d,d+1) for q in range(-d,d+1)
            if lo*den <= p*W+q*Z <= hi*den]

def vertices():
    # 2t, 2y, and t ± y break lines, plus the sides and a short vertical strip
    a=roots(T0,T2,14,2)+[T1,T2]
    b=roots(0,W,2*N+26,2)
    d=roots(-T2,W+T2,N+15,1)
    v=set()
    def push(t,y):
        if T0 <= t <= T2 and 0 <= y < W:
            v.add((t,y))
    for t in a:
        for y in b:
            push(t,y)
        for q in d:
            push(t,q-t)
            push(t,q+t)
    for y in b:
        for q in d:
            push(y-q,y)
            push(q-y,y)
    for q,p in product(d,repeat=2):
        push((q-p)//2,(p+q)//2)
    return sorted(v)

def geometry(t,y,*,cross=False):
    lo,hi=(-t)%W,(t-Z)%W
    assert hi <= lo
    first, last = W-t-2*Z, t+Z
    assert 0 < first <= last < hi <= lo < W
    def high(x):
        return hi <= x <= lo or first <= x <= last
    yr=[(y+j*Z)%W for j in range(-N,N+1)]
    groups=[]
    for j,x in enumerate(yr):
        if j and (high(yr[j-1]) or (cross and yr[j-1]==W-t-Z)):
            groups[-1].append(x)
        else:
            groups.append([x])
    assert max(map(len,groups)) <= (4 if cross else 2)
    mid=next(j for j,p in enumerate(groups) if y in p)
    # Reorder by pivot, left from near to far, right from near to far.
    groups=groups[mid:mid+1]+groups[:mid][::-1]+groups[mid+1:]
    for side in (groups[1:mid+1],groups[mid+1:]):
        assert len(side)>=3 and sum(map(len,side[2:-1])) >= 11
    # Only cells of the high set form tower bases.
    cuts={ (p-j*Z)%W for p in [lo,hi,first,last] for j in range(12) }
    for x in yr:
        for u in (x,-x):
            cuts.update((u-j*Z)%W for j in range(1,12))
    nodes=sorted(p for p in cuts if high(p))
    table={}
    length=0
    for x,v in zip(nodes,nodes[1:]):
        assert (v+x)%2==0
        a=(x+v)//2
        if not high(a):
            continue
        h=next(j for j in range(1,12) if high((a+j*Z)%W))
        assert h in (7,9,11)
        length+=h*(v-x)
        block=[]
        for j in range(1,h-3):
            u=(a+j*Z)%W
            row=tuple(sum((p-u)%W < E for point in group for p in (point,-point))
                      for group in groups)
            assert max(row)<=2
            block.append(row)
        key=tuple(block)
        table[key]=table.get(key,0)+v-x
    assert length==W
    return mid,sorted(table.items())

def calibrate(t,mid,table,side):
    """Two exact extremal paths suffice at a corner of the mass domain."""
    if t>T1:
        return False
    for x,v,cap in [(0,side,1),(side,0,2)]:
        free=total=0
        for block,d in table:
            ok=[i for i,row in enumerate(block) if row[x]<=cap and row[v]==0]
            choices=[()]+[(i,) for i in ok]+[(i,j) for i in ok for j in ok if i+4<=j]
            a,b=max((sum(block[i][x]==0 for i in subset),len(subset)) for subset in choices)
            free+=a*d
            total+=b*d
        if free<L-E+2*(t-T0) or total*100 < 9*W:
            return False
    return True

def caps(t,mid,table):
    return tuple(calibrate(t,mid,table,side) for side in (1,mid+1))

def special(box,cal):
    # Domain is contained in the analytic corner lemma.
    if len(box)<4:
        return False
    for i in (0,1):
        if (cal[i] and box[1-i][1]*100<=B and box[i+2][1]*100<=B
                and box[i][0]*100>=40*B and box[i][1]*100<=43*B):
            return True
    return False

def split(box,op):
    if op==0:
        assert len(box)<6
        yield box+[(0,v) for _,v in box[-2:]]
        return
    index=op-1
    assert 0 <= index < len(box)
    u,v=box[index]
    assert u<v and (u+v)%2==0
    for a,b in ((u,(u+v)//2),((u+v)//2,v)):
        row=box.copy()
        row[index]=(a,b)
        for j in range(index+2,len(box),2):
            row[j]=(row[j][0],min(row[j][1],b))
        for j in range(index-2,-1,-2):
            row[j]=(max(row[j][0],a),row[j][1])
        if all(a<=b for a,b in row):
            yield row

def corners(box):
    # Vertices of the intersection with the two monotone chains
    sides=[]
    for j in (0,1):
        bd=box[j::2]
        endpoints=sorted({w for pair in bd for w in pair})
        sides.append([p for p in product(*[[x for x in endpoints if a<=x<=b] for a,b in bd])
                     if all(x>=y for x,y in zip(p,p[1:]))])
    for x,y in product(*sides):
        yield [u for pair in zip(x,y) for u in pair]

def allowed_corner(t,y,mid,table):
    results=caps(t,mid,table)
    if t==T0:
        def peak(x):
            return Z-t <= x <= W//2-Z or x==W-t
        results=tuple(c and peak(x) for x,c in zip(((-y)%W,y),results))
    return results
