"""All large Pell grids. Sweep exact affine cuts of the corner construction.

Pairs (j,i) represent c0 + j*T + i. For each fixed nonzero difference
of j's, the sign after reduction modulo N is fixed by the limiting
irrational rotation. Equal j's use the ordinary integer tie breaker.
"""
from collections import Counter

if not __debug__:
    raise SystemExit("Run without -O.")

B=10**8
LOW=27518078
HIGH=27518080
assert 0<(39*LOW-9*B)**2 < 3*B**2 < (39*HIGH-9*B)**2

def sym(p):
    return 3-p[0],2-p[1]

def rank(p):
    a,b=p
    assert abs(a)<=20 and abs(b)<=20
    if a==0:
        return (0,b) if b>=0 else (B,b)
    q,r=divmod(a*LOW,B)
    assert a*HIGH//B==q and min(r,B-r)>100000
    return r,b

def inside(p,q,h):
    a,b=p[0]-q[0],p[1]-q[1]
    if a not in (0,1):
        r=rank((a,b))[0]
        r1=a*HIGH%B
        assert (r+100000<LOW and r1+100000<LOW) or min(r,r1)>HIGH+100000
    return rank((a,b))<(LOW,h)

def win(data,q,h):
    return sum(w for p,w in data.items() if inside(p,q,h))

def cells(data,h):
    # h=0 for T, h=1 for T+1
    cuts=sorted({q for j,i in data for q in [(j,i+1),(j-1,i+1-h)]},key=rank)
    for a,b in zip(cuts,cuts[1:]+cuts[:1]):
        if a[0]!=b[0]:
            assert abs(rank(a)[0]-rank(b)[0])>100000
        yield a,b

def check():
    main={(j,i):1 for j in range(4) for i in (j-4,j+3)}
    outer={(j,i):1 for j in range(4) for i in (-1,3)}
    for j in [-3,-2,-1]:
        for p,w in [((j,-1),1),((j,j+3),-3)]:
            outer[p]=outer[sym(p)]=w
    assert sum(main.values())==8 and sum(outer.values())==-4
    for a in main,outer:
        assert all(a[sym(p)]==w for p,w in a.items())

    # Check all nonbinary windows, as well as every exceptional target
    # j*T+i whose transposed short window is binary.
    seen=set()
    for a,b in cells(main,0):
        d=win(main,a,0)-2
        if d in (0,2):
            continue
        assert a[0]==b[0] and a[1]<b[1]
        for v in range(a[1],b[1]):
            p=(v,a[0])
            assert p not in seen
            seen.add(p)
            assert p in outer and outer[p]==d*(2-d)
    for j,i in outer:
        d=win(main,(i,j),0)-2
        assert (j,i) in main or outer[j,i]>=d*(2-d)

    long=Counter()
    for a,b in cells(set(main)|set(outer),1):
        count=win(main,a,1)
        score=win(outer,a,1)
        assert count>=2
        if count==2:
            assert score>=-2
        long[count,score]+=1
    print(f'Corner sweep passed {len(seen)} nonbinary short starts and '
          f'{sum(long.values())} full blocks of long starts')

if __name__=='__main__':
    check()
