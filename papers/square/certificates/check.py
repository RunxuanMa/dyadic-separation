"""Replay exact interval and local-rigidity certificates in the closed unit square.

Run python3 check.py. Only the Python standard library is needed.
All arithmetic used for acceptance is integer arithmetic.
"""
import json
from itertools import combinations
from math import isqrt
from pathlib import Path
from instances import site, A, B, C, D, pair

UNIT = 60_000_000
RAD = UNIT // 1000
DEN = 10**9
LOW = isqrt(3 * DEN**2)
HIGH = LOW + 1
K = 10_000
WIDTH = 100_000  # band in squared spacing: 1/WIDTH
QMAX = 72         # contraction in thousandths
PLANE = (6,0)
ZERO = (0,0)
PATH = Path(__file__).with_name('proof.json')

def need(c, why="invalid certificate"):
    if not c:
        raise ValueError(why)

def sub(a,b):
    return (a[0]-b[0], a[1]-b[1])

def add(a,b):
    return (a[0]+b[0], a[1]+b[1])

def scale(k,a):
    return (k*a[0], k*a[1])

def sq(a):
    return (a[0]**2 + 3*a[1]**2, 2*a[0]*a[1])

def dist2(p,q):
    return add(sq(sub(p[0],q[0])), sq(sub(p[1],q[1])))

def lo(a):
    return a[0]*DEN + a[1]*(LOW if a[1]>=0 else HIGH)

def hi(a):
    return -lo(scale(-1,a))

def segment(a):
    return (lo(a)*UNIT//(6*DEN), -(-hi(a)*UNIT//(6*DEN)))

def contact_rows(p,t2):
    """Return (outward rows, quadratic coefficients), with row units 1/6."""
    rows = []
    for i,q in enumerate(p):
        for j,y in enumerate(q):
            need(lo(y)>=0 and hi(y)<=6*DEN)
            if y in (ZERO,PLANE):
                r = [ZERO]*(2*len(p))
                r[2*i+j] = PLANE if y==PLANE else scale(-1,PLANE)
                rows.append((r,0))
        for k in range(i):
            d = sub(dist2(q,p[k]), t2)
            need(lo(d)>=0)
            if d==ZERO:
                r = [ZERO]*(2*len(p))
                for j in range(2):
                    r[2*i+j] = sub(p[k][j], q[j])
                    r[2*k+j] = sub(q[j],p[k][j])
                rows.append((r,4))
    return rows

def dual_bound(rows, ix, sign, witness):
    size = len(rows[0][0])
    residual = [ZERO]*size
    residual[ix] = scale(-K*sign,PLANE)
    cost = 0
    for index,weight in witness:
        need(type(index) is int and 0<=index<len(rows))
        need(type(weight) is int and weight>=0)
        row,charge = rows[index]
        cost += weight*charge
        residual = [add(a, scale(weight,b)) for a,b in zip(residual,row)]
    err = sum(max(hi(a),-lo(a)) for a in residual)
    numerator = err*UNIT + cost*RAD*6*DEN
    denominator = 6*DEN*UNIT*K
    need(numerator < denominator, "non-contracting dual bound")
    return (1000*numerator+denominator-1)//denominator

def seven_corner(p):
    """Independent strict corner bound for the seventh point."""
    def bounds(z):
        ans = 0
        for q in p:
            d = dist2(tuple(map(pair,z)),q)
            if z==A:
                ans += isqrt(lo(d)*UNIT**2//(36*DEN))
            else:
                ans += isqrt(hi(d)*UNIT**2//(36*DEN)) + 1
        return ans
    need(bounds(A)>9*UNIT//10+max(bounds(B),bounds(C),bounds(D)))

def problem(n):
    t2, allpoints = site(n)
    need(len(allpoints)==n)
    p = allpoints[:-1] if n==7 else allpoints
    contact_rows(allpoints,t2)
    rows = contact_rows(p,t2)
    need(any(cost==4 for _,cost in rows))
    if n==7:
        need(allpoints[-1]==(ZERO,ZERO))
        seven_corner(p)
    m = lo(t2)*UNIT**2//(36*DEN)-UNIT**2//WIDTH
    need((36*m*WIDTH+36*UNIT**2)*DEN <= lo(t2)*UNIT**2*WIDTH)
    need(2*(UNIT//3)**2<m)
    targets = []
    for q in p:
        box = []
        for u in q:
            a,b = segment(u)
            box.append((b-RAD,a+RAD))
        targets.append(box)
    return m,targets,rows

def starts(n):
    d = UNIT//3
    for ids in combinations(range(9),n):
        yield [(z*d,z*d+d) for i in ids for z in (i%3,i//3)]

def contract(b,m):
    """At most six sweeps. Return False only on a proved contradiction."""
    for _ in range(6):
        old = b.copy()
        for i in range(0,len(b),2):
            for j in range(0,i,2):
                for axis in (0,1):
                    a,c = i+axis,j+axis
                    x,y = b[a^1],b[c^1]
                    v = max(x[1]-y[0],y[1]-x[0])
                    gap = isqrt(max(0,m-v*v))
                    if b[c][1]-b[a][0]<gap:
                        if b[a][1]-b[c][0]<gap:
                            return False
                        a,c = c,a
                    elif b[a][1]-b[c][0]>=gap:
                        continue
                    b[a]=(b[a][0],min(b[a][1],b[c][1]-gap))
                    b[c]=(max(b[c][0],b[a][0]+gap),b[c][1])
        if b==old:
            break
    return True

def image(b,j,g):
    x,y = b[2*j+(g&1)],b[2*j+1-(g&1)]
    def flip(a):
        return (UNIT-a[1],UNIT-a[0])
    return (flip(x) if g&2 else x, flip(y) if g&4 else y)

def fits(b,j,g,target):
    return all(u<=a<=h<=v for (a,h),(u,v) in zip(image(b,j,g),target))

def divide(b,q):
    need(type(q) is int and 0<=q<len(b))
    a,c = b[q]
    d = (a+c)//2
    need(a<d<c)
    u,v = b.copy(), b.copy()
    u[q] = (a,d)
    v[q] = (d,c)
    return u,v

def replay(b,m,targets,node,counts):
    if not contract(b,m):
        need(node=="!", "expected infeasibility leaf")
        counts[0]+=1
        return
    need(type(node) is list and len(node)>0)
    if node[0]=="fit":
        _, g, *js = node
        need(type(g) is int and 0<=g<8)
        need(len(js)==len(targets) and len(set(js))==len(js))
        for j,w in zip(js,targets):
            need(type(j) is int and 0<=2*j<len(b))
            need(fits(b,j,g,w), "claimed inclusion failed")
        counts[1]+=1
        return
    q,left,right = node
    u,v = divide(b,q)
    counts[2]+=1
    replay(u,m,targets,left,counts)
    replay(v,m,targets,right,counts)

def verify(n,certificate):
    need(UNIT%3000==0 and UNIT**2%WIDTH==0 and LOW**2<=3*DEN**2<HIGH**2)
    need(1000*RAD==UNIT)
    m,targets,rows = problem(n)
    dual = certificate['dual']
    need(len(dual)==4*len(targets))
    bound = max(dual_bound(rows,i//2,1-2*(i%2),w) for i,w in enumerate(dual))
    need(bound<=QMAX)
    # C <= q/(4*rho) and M <= C * gap / (2*(1-q)) <= 10*gap.
    need(QMAX*UNIT <= 10*8*RAD*(1000-QMAX))
    trees = certificate['cover']
    roots = list(starts(n))
    need(len(roots)==len(trees), "incomplete initial cover")
    counts = [0,0,0]
    for b,t in zip(roots,trees):
        replay(b,m,targets,t,counts)
    need(counts[0]+counts[1]==len(roots)+counts[2])
    return [n,len(targets),len(rows),len(dual),bound,len(roots)]+counts

if __name__=="__main__":
    cert = json.loads(PATH.read_text())
    print("n  sites  rows  duals  permille  roots  impossible  fit  splits")
    for n in range(2,10):
        print(*verify(n,cert[str(n)]),sep='  ')
    print("PASS")
