"""Closed wall cases for Endpoint.md. Run with python3 scripts/peak_paths/wall.py."""
import gzip
import json
from pathlib import Path
from geometry import (W,Z,E,T0,N,Q,B,Khi,glo,vertices,geometry,split)
from check import UNIT,leaf

if not __debug__:
    raise SystemExit("Run without -O.")

FILE=Path(__file__).with_name('wall.json.gz')
TARGET=83*Q//100
BETA=(W-Z)//2
LAST=19


def crossing():
    return [(t,y) for t,y in vertices()
            if any((y+j*Z+t+Z)%W==0 for j in range(-N,N))]


def reflected():
    # Intersections of two moving endpoints or one moving and one fixed.
    # t and -t have integer z shifts. The other endpoints have half shifts.
    vals={T0,Z//2}
    for b in range(-72,73):
        for a in range(-23,24):
            v=(a*W+b*Z)//2
            if T0<=v<=Z//2:
                vals.add(v)
    return sorted(vals)


def columns(t,double=False):
    intervals=[(T0,t),(W-t-Z,W-BETA),(W+t-Z,W-t)]
    def high(x):
        return any(l<=x%W<=h for l,h in intervals)
    endpoints=[p for iv in intervals for p in iv]
    group=[]
    sizes=[]
    for center in ([BETA,BETA+W//2] if double else [BETA]):
        seq=[(center-i*Z)%W for i in range(1,LAST+1)]
        blocks=[[seq[0]]]
        # The gap between the first two is controlled separately.
        for i,x in enumerate(seq[1:],start=2):
            if i>2 and high(x):
                blocks[-1].append(x)
            else:
                blocks.append([x])
        assert max(map(len,blocks))<=3
        assert sum(map(len,blocks[1:-1]))>=11
        sizes.append(len(blocks))
        group.extend(blocks)

    points={(x-i*Z)%W for x in endpoints for i in range(12)}
    for block in group:
        for x in block:
            points.update((a-i*Z)%W for a in (x,-x) for i in range(1,12))
    pts=sorted(x for x in points if high(x))
    tot=0
    obj={}
    for l,h in zip(pts,pts[1:]):
        assert (l+h)%2==0
        v=(l+h)//2
        if not high(v):
            continue
        first=next(i for i in range(1,12) if high(v+i*Z))
        assert 7<=first<=11
        tot+=first*(h-l)
        rows=[]
        for i in range(1,first-3):
            s=v+i*Z
            row=tuple(sum((a-s)%W<E for x in block for a in (x,-x)) for block in group)
            assert max(row)<=2
            rows.append(row)
        key=tuple(rows)
        obj[key]=obj.get(key,0)+h-l
    assert tot==W
    return sizes,sorted(obj.items())


def symmetric(t,double,hint):
    sizes,table=columns(t,double)
    weights=[0]*sum(sizes)
    assert all(type(y)==int and y>=0 for y in hint)
    assert sum(hint)*Q>=Khi*UNIT
    i=0
    for block,length in table:
        data=hint[i:i+len(block)]
        assert len(data)==len(block)
        for j,row in enumerate(block):
            assert sum(data[j:j+4])*Q*W<=UNIT*glo*(length-10**15)
            for k,v in enumerate(row):
                weights[k]+=v*data[j]
        i+=len(block)
    assert i==len(hint)
    for d in sizes:
        charge,weights=weights[:d],weights[d:]
        s=charge[0]
        assert s*len(sizes)*Q < TARGET*UNIT
        for x in charge[1:]:
            assert (x-s)*len(sizes)*Q < 4*TARGET*UNIT
            s+=x
    assert not weights


def walk(t,y,node):
    mid,table=geometry(t,y,cross=True)
    def visit(box,tree):
        if tree[0]==-1:
            assert len(tree)==2 and leaf(t,mid,table,box,tree[1],target=TARGET)
            return 1
        children=list(split(box,tree[0]))
        assert children and len(children)==len(tree)-1
        return sum(visit(b,part) for b,part in zip(children,tree[1:]))
    return visit([(0,B//2)]*2,node)


if __name__=='__main__':
    with gzip.open(FILE,'rt') as file:
        data,hints,two=json.load(file)
    walls=crossing()
    positions=reflected()
    assert len(data)==len(walls) and len(hints)==len(positions)
    cnt=sum(walk(t,y,hint) for (t,y),hint in zip(walls,data))
    for t,hint in zip(positions,hints):
        symmetric(t,False,hint)
    symmetric(Z//2,True,two)
    print(f'Passed {len(walls)} crossing vertices, {cnt} leaves, '
          f'{len(hints)} single pairs, one double pair')
