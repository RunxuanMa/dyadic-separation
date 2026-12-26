"""Second implementation of the phase vertices and column labels.

Run with python3 scripts/peak_paths/audit.py. Two rational endpoints
bracket z. We build the arrangement by intersecting lines and reconstruct
the labelled columns from the entire rotation partition, including the
two signs separately. The primary proof replay is check.py.
"""
from collections import defaultdict
from itertools import combinations
from math import isqrt
from geometry import D, Z0, W, N, vertices, geometry

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")

# Recover the coefficients of every primary point/length. This audit
# uses a different denominator on both sides of z.
B=10**27
ZL=(9*B+isqrt(3*B*B))//39
assert 0 < (39*ZL-9*B)**2 < 3*B*B < (39*(ZL+1)-9*B)**2
U=40000*B
inv=pow(Z0,-1,D)

def change(x,k):
    b=(x*inv+D//2)%D-D//2
    a=(x-b*Z0)//D
    assert a*D+b*Z0==x
    assert max(abs(a),abs(b))<10**14
    return a*B+b*k

def intersections(k):
    z=40000*k
    left=(U-3*z)//2
    right=U//4-z//2
    lines={(1,0,left),(1,0,left+U//10000),(1,0,right),(0,1,0),(0,1,U)}
    for a,b,d in ((2,0,14),(0,2,64),(1,1,34),(-1,1,34)):
        possible=[a*t+b*y for t in (left,right) for y in (0,U)]
        for j in range(-d,d+1):
            for h in range(-22,23):
                s=h*U+j*z
                if min(possible)<=s<=max(possible):
                    lines.add((a,b,s))
    pts=set()
    for (a,b,c),(d,e,f) in combinations(lines,2):
        den=a*e-b*d
        if den:
            t,r=divmod(c*e-b*f,den)
            y,v=divmod(a*f-c*d,den)
            assert not r and not v
            if left<=t<=right and 0<=y<U:
                pts.add((t,y))
    return sorted(pts)

def columns(t,y,k):
    z=40000*k
    e=4*z-U
    sites=[t,t+z,U-t-z,U-t]
    # Include the isolated marker when the middle gap equals z.
    # The other exact z gaps are low-to-low junctions.
    def high(x):
        x%=U
        return sites[2]-z<=x<=sites[1] or U+sites[0]-z<=x<=sites[3]
    boundaries=(sites[2]-z,sites[1],U+sites[0]-z,sites[3])
    js=list(range(-N,N+1))
    br=[0]+[i+1 for i,j in enumerate(js[:-1]) if not high(y+j*z)]+[len(js)]
    blocks=[js[i:j] for i,j in zip(br,br[1:])]
    o=next(i for i,T in enumerate(blocks) if 0 in T)
    blocks=blocks[o:o+1]+blocks[:o][::-1]+blocks[o+1:]
    group={j:i for i,l in enumerate(blocks) for j in l}
    points=sorted(((s*(y+j*z))%U,group[j]) for j in js for s in (-1,1))
    cuts={0,U}
    for x in boundaries:
        cuts.update((x-j*z)%U for j in range(12))
    for x,_ in points:
        cuts.update((x-j*z)%U for j in range(1,12))
    grid=sorted(cuts)
    out=defaultdict(int)
    for x,v in zip(grid,grid[1:]):
        assert (x+v)%2==0
        b=(x+v)//2
        if not high(b):
            continue
        row=[]
        for j in range(1,12):
            m=(b+j*z)%U
            if high(m):
                assert j in (7,9,11)
                break
            u=[0]*len(blocks)
            for p,w in points:
                if m<p<m+e or m<p+U<m+e:
                    u[w]+=1
            row.append(tuple(u))
        else:
            raise AssertionError('uncovered orbit')
        out[tuple(row[:-3])]+=v-x
    return o,sorted(out.items())

if __name__=='__main__':
    pts=vertices()
    totals=[]
    for k in [ZL,ZL+1]:
        end=intersections(k)
        assert end==[(change(t,k),change(y,k)) for t,y in pts]
        count=0
        for (t,y),(t1,y1) in zip(pts,end):
            a,T=geometry(t,y)
            b,V=columns(t1,y1,k)
            assert (a,[(obj,change(length,k)) for obj,length in T])==(b,V)
            count+=len(T)
        totals.append(count)
    print(f'Both rational endpoints match {len(pts)} vertices and {totals[0]} pooled columns each')
