"""Independent integer checker. Run with python3 scripts/peak_paths/check.py."""
import gzip
import json
from pathlib import Path
from geometry import (B, Q, W, Z, T0, Khi, glo, bound, allowed_corner, corners, split,
                      geometry, special, vertices)

if not __debug__:
    raise SystemExit("Assertions are required. Run without -O.")
UNIT=10**10
PATH=Path(__file__).with_name('paths.json.gz')

def leaf(t,mid,table,box,hint,*,target=None):
    if target is None:
        target=bound(t)
    values=dict(hint)
    assert len(values)==len(hint)
    assert all(type(v)==int and v>0 and type(i)==int and i>=0 for i,v in hint)
    weights=[0]*len(table[0][0][0])
    i=0
    for block,d in table:
        alloc=[values.get(i+j,0) for j in range(len(block))]
        for j in range(len(block)):
            if sum(alloc[j:j+4])*Q*W > UNIT*(d-10**15)*glo:
                return False
        i+=len(block)
        for a,row in zip(alloc,block):
            if a:
                for j,w in enumerate(row):
                    weights[j]+=a*w
    if not all(j<i for j in values) or sum(values.values())*Q < Khi*UNIT:
        return False
    left=weights[1:mid+1]
    right=weights[mid+1:]
    fixed=len(box)//2-1
    tail=0
    for pos,side in enumerate((left,right)):
        q=0
        best=0
        for w in side[fixed:]:
            for a in box[2*fixed+pos]:
                best=max(best,w*a*a-q*a*(B-a))
            q+=w
        tail+=best
    for x in corners(box):
        a,b=x[:2]
        cost=weights[0]*((B-a-b)**2-a*b)
        for j,(s,h) in enumerate(zip(x,x[2:])):
            cost+=(left,right)[j%2][j//2]*((s-h)**2-h*(B-s))
        if (cost+tail)*Q >= target*UNIT*B*B:
            return False
    return True

def replay(t,y,proof):
    mid,table=geometry(t,y)
    cal=allowed_corner(t,y,mid,table)
    def walk(box,p):
        if p is None:
            assert special(box,cal)
            return 0,1
        if p[0]==-1:
            assert leaf(t,mid,table,box,p[1])
            return 1,0
        pieces=list(split(box,p[0]))
        assert len(pieces)==len(p)-1
        counts=[walk(child,q) for child,q in zip(pieces,p[1:])]
        return tuple(map(sum,zip(*counts)))
    return walk([(0,B//2)]*2,proof)

def check_edge(points):
    edge=[y for t,y in points if t==T0]
    # Right and left are indexed by +1 and -1.
    def orientations(y):
        return [a for a in (1,-1) if Z-T0 <= (a*y)%W <= W//2-Z or (a*y)%W==W-T0]
    def high(z):
        return (T0-Z)%W <= z%W <= W-T0 or z%W==T0+Z
    def isolated(y,a):
        left=min(a,0)
        return not any(high(y+i*Z) for i in range(left-1,left+2))
    for x,y in zip(edge,edge[1:]+edge[:1]):
        for a in orientations(x):
            for b in orientations(y):
                assert a==b
                assert all(Z-T0 <= (a*v)%W <= W//2-Z for v in (x,y))
                assert isolated(x,a) or isolated(y,b)

if __name__=='__main__':
    with gzip.open(PATH,'rt') as file:
        data=json.load(file)
    points=vertices()
    check_edge(points)
    import anchor
    assert anchor.check(points)==48
    assert len(data)==len(points)
    a=b=0
    for (t,y),proof in zip(points,data):
        x,z=replay(t,y,proof)
        a+=x
        b+=z
    print(f'Passed {len(points)} phase vertices, {a} strict and {b} corner leaves')
