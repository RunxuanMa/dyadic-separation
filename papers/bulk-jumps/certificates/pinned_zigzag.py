"""Exact finite checks for PinnedZigzag and TwoRowTrap, Python 3.10+.

First enumerate ideal contacts and their first angular derivatives.  Then
use integer intervals to build finite positive openings.  The induction in
the proof, and not the finite range of this script, handles arbitrary d.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

def add(p, q):
    return (p[0]+q[0], p[1]+q[1])

def sub(p, q):
    return (p[0]-q[0], p[1]-q[1])

def scale(c, p):
    return (c*p[0], c*p[1])

def dot(p, q):
    return p[0]*q[0] + p[1]*q[1]

# (s,j) means (s+j/2,-sqrt(3)*j/2)
def twice_dot(p, q):
    return 2*dot(p, q)+p[0]*q[1]+p[1]*q[0]

def rotation(p):
    """sqrt(3) times counterclockwise quarter turn, in lattice coordinates."""
    return (p[0]+2*p[1], -2*p[0]-p[1])

def key(p, q):
    return tuple(sorted((p, q)))

def ideal(d):
    """Return positions and their derivatives multiplied by 2 sqrt(3)."""
    x = {'x0': (-1,0), 'C': (1,-1)}
    v = {'x0': (0,0), 'C': scale(2, rotation(x['C']))}
    for i in range(1, d+1):
        e = (1,0) if i%2 else (-1,1)
        de = (0,0) if i%2 else scale(2,rotation(e))
        x[f'x{i}'] = add(x[f'x{i-1}'], e)
        v[f'x{i}'] = add(v[f'x{i-1}'], de)
        x[f'R{i}'] = add(x[f'x{i}'],e)
        v[f'R{i}'] = add(v[f'x{i}'],de)
    x['R0'] = sub(x['x2'], (1,0))
    v['R0'] = sub(v['x2'], rotation((1,0)))
    return x,v

def pattern(d):
    contacts,opening = set(),set()
    for i in range(1,d+1):
        moving = f'x{i}'
        for a in [f'x{i-1}',f'R{i}',('C' if i==1 else f'R{i-2}')]:
            contacts.add(key(moving,a))
        if i>=2:
            opening.add(key(moving,f'x{i-2}'))
        if i>=3:
            opening.add(key(f'R{i}',f'R{i-2}'))
    for p,q in [('R2','R0'),('R0','x0'),('C','R1')]:
        opening.add(key(p,q))
    return contacts,opening

NEIGHBORS = [a for a in product(range(-1,2),repeat=2) if twice_dot(a,a)==2]
assert len(NEIGHBORS)==6

def check_lattice(d):
    x,v = ideal(d)
    back = {p:n for n,p in x.items()}
    assert len(back)==len(x)
    units = {key(n,back[add(p,a)]) for n,p in x.items()
             for a in NEIGHBORS if add(p,a) in back}
    contact,opening = pattern(d)
    assert units == contact | opening and contact.isdisjoint(opening)
    for n,m in units:
        # This is the derivative of the squared length times 2 sqrt(3).
        r = twice_dot(sub(x[n],x[m]),sub(v[n],v[m]))
        if (n,m) in opening:
            assert r>=3
        else:
            assert r==0
    prev = None
    for i in range(1,d+1):
        e = sub(x[f'x{i}'],x[f'x{i-1}'])
        normal = scale(-1 if i%2 else 1,rotation(e))
        blocker = 'C' if i==1 else f'R{i-2}'
        assert twice_dot(normal,sub(x[f'x{i}'],x[blocker]))==3
        if prev is not None:
            assert twice_dot(prev,e)==3
            assert twice_dot(normal,sub(x[f'x{i}'],x[f'x{i-2}']))==3
        prev = normal
    if d%2:
        j=d//2
        missing = {(i,add(x[f'x{i}'],a)) for i in range(1,d+1)
                   for a in NEIGHBORS if add(x[f'x{i}'],a) not in back}
        assert missing=={(1,(0,-1)),(d-1,(-1,j+1)),(d,(-1,j+1)),(d,(0,j+1))}
        expected = {(-2,j+1),(1,-1)} | {(s,0) for s in (-1,0,1)}
        expected |= {(s,z) for s in range(-2,2) for z in range(1,j+1)}
        assert set(back)==expected
        # Exact transverse lane and half-step coordinates.
        for i in range(1,d+1):
            s,z=x[f'x{i}']
            assert s in (0,-1) and s+2*z==i-1
    return len(units)

class Box:
    """[a/Q,b/Q] with outward rounding, using only integers."""
    Q=1
    def __init__(self,a,b=None):
        self.a=a
        self.b=b if b is not None else a
        assert self.a<=self.b
    def __neg__(self):
        return Box(-self.b,-self.a)
    def __add__(self,v):
        return Box(self.a+v.a, self.b+v.b)
    def __sub__(self,v):
        return self+(-v)
    def __mul__(self,v):
        z=[a*b for a in (self.a,self.b) for b in (v.a,v.b)]
        return Box(min(z)//self.Q,-((-max(z))//self.Q))
    def __truediv__(self,v):
        assert v.a>0
        return self*Box(self.Q**2//v.b,-((-self.Q**2)//v.a))
    def sqrt(self):
        assert self.a>=0
        return Box(isqrt(self.a*self.Q),isqrt(self.b*self.Q)+1)

def turn(p):
    return -p[1],p[0]

def rotated(p,c,s):
    return add(scale(c,p),scale(s,turn(p)))

def check_intersections(d):
    power=12*(2**d)
    bits=power+230
    Box.Q=q=1<<bits
    zero,one,two=Box(0),Box(q),Box(2*q)
    half=Box(q//2)
    # tan(epsilon/4)=2^-16
    t=Box(q>>16)
    ch,sh=(one-t*t)/(one+t*t),(two*t)/(one+t*t)
    c,s=ch*ch-sh*sh,two*ch*sh
    alpha=(two+one).sqrt()*half
    even=rotated((-half,-alpha),c,s)
    x={'x0':(-one,zero),'C':rotated((half,alpha),c,s)}
    for i in range(1,d+1):
        e=(one,zero) if i%2 else even
        x[f'x{i}']=add(x[f'x{i-1}'],e)
        x[f'R{i}']=add(x[f'x{i}'],e)
    x['R0']=sub(x['x2'],(ch,sh))
    # Independently construct the circle intersections from their centers.
    tau=Box(q>>power)
    target=(one+tau)*(one+tau)
    y=dict(x)
    kept=set()
    for i in range(1,d+1):
        before=y[f'x{i-1}']
        after=x[f'R{i}']
        m=scale(half,add(before,after))
        chord=sub(after,before)
        normal=turn(chord)
        if i%2:
            normal=scale(-one,normal)
        factor=(target/dot(chord,chord)-half*half).sqrt()
        name=f'x{i}'
        y[name]=add(m,scale(factor,normal))
        kept|={key(name,f'x{i-1}'),key(name,f'R{i}')}
        delta=sub(y[name],x[name])
        normal=(zero,-one) if i%2 else turn(even)
        advance=dot(delta,normal)
        assert advance.a>0
        if i==d:
            assert (q>>13)<advance.a<=advance.b<(q>>11)
    for n,m in combinations(x,2):
        w=sub(y[n],y[m])
        gap=dot(w,w)-target
        if key(n,m) in kept:
            assert gap.a<=0<=gap.b
        else:
            assert gap.a>0,(d,n,m)
    return len(x)*(len(x)-1)//2

def check_comparison():
    # In (9), first coefficient in each line and also the ratio of the
    # second coefficient to t+t* are within 1/50 of 2,2 and 1 respectively.
    # Elimination with minimal previous coefficient 1 gives the estimates.
    checks=0
    pm=[F(-1,50),F(1,50)]
    for x,y,z in product(pm,repeat=3):
        a,b,g=2+x,2+y,1+z
        assert 1 < b/a+g < 3
        assert 1/a<1 and g/b<1
        checks+=1
    # Exact concavity step in the two-row projection bound. With w=|dv|/alpha,
    # (1-3w^2/4)-(1-w/2)^2=w(1-w).
    for j in range(1025):
        w=F(j,1024)
        assert 1-3*w*w/4-(1-w/2)**2==w*(1-w)>=0
        checks+=1
    return checks

if __name__=='__main__':
    print('ideal unit pairs',sum(check_lattice(d) for d in [*range(2,101),255,512,2049]))
    print('positive opening pairs',sum(check_intersections(d) for d in (2,3,4,5,7,9,10)))
    print('rational checks',check_comparison())
