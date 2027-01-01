"""Exact checks of DoubleTurn. Only stdlib. Python 3.10+.

Coordinates of geometric vectors are in the (H,B) basis. The doubled
Euclidean inner product has Gram matrix [[2,-1],[-1,2]]. At each site
a bit marks a direction with known nonnegative velocity projection.
Conic closure and active edges supply a discrete rigidity certificate.
"""
from fractions import Fraction as F
from itertools import product
from collections import deque
from argparse import ArgumentParser
from functools import lru_cache

H, A, B = (1, 0), (1, 1), (0, 1)
steps = [(1, 0), (0, 1), (-1, 1)]
zero = (0, 0)

def add(x, y):
    return (x[0]+y[0], x[1]+y[1])

def mul(t, x):
    return (t*x[0], t*x[1])

def sub(x, y):
    return add(x, mul(-1, y))

def det(x, y):
    return x[0]*y[1]-x[1]*y[0]

def norm2(x):
    a,b=x
    return a*a-a*b+b*b

def zone(p, t):
    q = p+t
    if p<=0:
        if q<0: return 1
        if q==0: return 2
    if t>0 and q>0: return 3
    if p>0 and q<=0: return 4
    assert t<=0 and q>0
    return 5

def geometry(N):
    # tan(half angle) = sqrt(3)/N. g = sqrt(3)*N/(N^2+3).
    assert N>=70 and 3*(40*N)**2 <= (N*N+3)**2
    c, gamma = F(N*N-3, N*N+3), F(2*N, N*N+3)
    l,r,d = c-gamma, c+gamma, 2*gamma
    h1, a1, b1 = (l,-d), (r,l), (d,r)
    assert sub(a1,h1)==b1
    assert all(norm2(v)==1 for v in (h1,a1,b1))
    k = l/r
    M = k*k
    assert min(l,r,d,k,M)>0
    assert add(mul(-l,A),add(mul(r,B),h1))==zero
    assert sub(sub(mul(k,a1),h1),mul(1/r,B))==zero
    assert sub(add(mul(M,b1),mul(k/r,H)),mul(k,a1))==zero
    assert mul(M,b1)==add(mul(M*r,B),mul(M*d,H))

    a,b = sub(a1,A),sub(h1,H)
    displacement = [None,zero,a,mul(2,a),b,add(a,b)]
    assert max(map(norm2,displacement[1:]))<F(1,64)
    assert F(5,4)**2<3    # non-neighbours are safe after 2/8
    crossing = {}
    for p,t in product(range(-5,6),repeat=2):
        for j,(dp,dt) in enumerate(steps):
            i,z = zone(p,t),zone(p+dp,t+dt)
            if i!=z:
                v = add([H,A,B][j],sub(displacement[z],displacement[i]))
                assert norm2(v)>=1
                if norm2(v)==1: assert v==[h1,a1,b1][j]
                crossing[j,i,z]=norm2(v)==1
    assert len(crossing)==12
    assert {k for k,v in crossing.items() if v}=={
      (0,1,4),(0,2,5),(1,1,2),(1,2,3),(1,4,5),(2,4,2),(2,5,3)}
    # All three steps of the loaded finite chain.
    corners=[(0,-1),(1,-1),(1,0),(0,1)]
    for i,(x,y) in enumerate(zip(corners,corners[1:])):
        assert sub(y,x)==steps[i] and crossing[i,zone(*x),zone(*y)]
    rays=[(0,1,-1),(0,2,1),(1,2,-1),(2,0,1),(3,2,1),(3,0,1)]
    for i,j,sgn in rays:
        for t in range(1,20):
            assert zone(*add(corners[i],mul(sgn*t,steps[j])))==zone(*corners[i])
    directions=[H,a1,A,b1,B,mul(-1,h1)]
    directions += [mul(-1,v) for v in directions]
    assert all(det(directions[i],directions[(i+1)%12])>0 for i in range(12))
    return crossing,directions

def rigidity(radius,N):
    crossing,D=geometry(N)
    full=(1<<12)-1
    # If two projections are nonnegative, every direction in their
    # positive cone also has nonnegative projection. Never interpolate
    # between antipodes. Iterate until stable.
    cones=[]
    for i,x in enumerate(D):
        for j,y in enumerate(D):
            if det(x,y)>0:
                cones.append(((1<<i)|(1<<j),sum(1<<k for k,z in enumerate(D)
                               if det(x,z)>=0 and det(z,y)>=0)))
    @lru_cache(None)
    def closure(mask):
        old=-1
        while mask!=old:
            old=mask
            for pair,cone in cones:
                if mask&pair==pair: mask|=cone
        return mask
    sites={(p,t) for p,t in product(range(-radius,radius+1),repeat=2)
           if abs(p+t)<=radius}
    edges={x:[] for x in sites}
    known={x:0 for x in sites}
    todo=deque()
    def insert(x,i):
        b=1<<i
        before=known[x]
        if before&b:return
        known[x]=closure(before|b)
        todo.append((x,before^known[x]))
    for x in sites:
        for j,step in enumerate(steps):
            for sgn in [-1,1]:
                y=add(x,mul(sgn,step))
                u,v = (x,y) if sgn==1 else (y,x)
                i,h=zone(*u),zone(*v)
                if i!=h and not crossing[j,i,h]:continue
                k=(2*j-int(i!=h)+6*(sgn<0))%12
                if y in sites:
                    edges[x].append((k,y))
                else:
                    insert(x,(k+6)%12)
    while todo:
        x,bits=todo.popleft()
        for k,y in edges[x]:
            if bits&(1<<k): insert(y,k)
    assert all(z==full for z in known.values())
    return len(sites)

def limits():
    # (horizontal/sqrt(3), vertical) in g units at g=0+.
    W=[None,(0,0),(1,-1),(2,-2),(0,-2),(1,-3)]
    def v(i,eps):
        u,w=W[i]
        return F(w+eps*u,2)
    gaps=[v(i,eps)-v(j,eps) for i,j,eps in
          [(1,4,1),(4,5,-1),(1,3,-1),(3,3,-1)]]
    assert gaps==[1,1,2,0]
    for m in range(61):
        t=F(m,20)
        assert sum(max(0,z-t) for z in gaps[2:])==sum(max(0,z-t/2) for z in gaps[:2])
    for p in range(1,12):
        assert sum(z**p for z in gaps[2:])==2**(p-1)*sum(z**p for z in gaps[:2])

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not use -O.")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--radius",type=int,default=32)
    parser.add_argument("--through",type=int,default=102)
    args=parser.parse_args()
    assert args.through>=70 and args.radius>=1
    for t in range(70,args.through+1):
        geometry(t)
    limits()
    for t in [70,103,1000]:
        print("PASS radius, denominator, vertices:",args.radius,t,rigidity(args.radius,t))
    print("PASS all exact checks; rational rotation parameters:",args.through-69)
