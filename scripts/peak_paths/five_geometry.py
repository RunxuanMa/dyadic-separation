"""Exact geometry of five coupled diagonal cycles at norm 50.

Linear expressions are represented by very accurate integer embeddings.
See the accompanying proof for the separation and interpolation bounds.
"""
from itertools import product
from math import isqrt

BASE = 2**160
W = 10_000*BASE
E = 5_000*(isqrt(3*BASE**2)-BASE)
J = (W+2*E)//5
L = W-E
A = L-J
CUT = W//10000
STEPS = 18
RANGE = 24
SCALE = 10**11
B = 1 << 26
ROOT = 33182136
assert 0 < E-A < J < E < L
assert 0 < CUT < E//2
assert W % 4 == E % 4 == 0


def shift(t, i):
    v, a = divmod(i, 5)
    return v*E + [0,t,t,E-t,E-t][a]


def target(t):
    return E-A-2*min(t, CUT)


def lines():
    """Allowed changes of order, including the change in the target."""
    sides = [(1,0,x) for x in [0,CUT,E//2]]
    bounds = [(0,1,0),(0,1,W)]
    for b in range(-12, 13):
        for v in range(-9,10):
            p = v*W+b*E
            if 0 < p < 2*W:
                bounds.append((0,1,p//2))
            if -6 <= b <= 6:
                if 0 <= p <= W+E//2:
                    bounds.append((1,1,p))
                if -E//2 <= p <= W:
                    bounds.append((-1,1,p))
    return sides + list(set(bounds))


def vertices():
    """List a vertex once per distinct open-sector limit and pivot layer."""
    raw = set()
    for (a,b,c),(d,e,f) in product(lines(),repeat=2):
        det = a*e-b*d
        if det:
            t = (c*e-b*f)//det
            y = (a*f-c*d)//det
            if 0 <= t <= E//2 and 0 <= y <= W:
                raw.add((t,y))
    out = set()
    for t,y in raw:
        for layer in range(5):
            for i,j in [(2,1),(1,2),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2),(2,-1)]:
                if 0 < t+i < E//2 and 0 < y+j < W:
                    seq = tuple((y+j+shift(t+i,layer+h))//W
                                for h in range(-RANGE,RANGE+1))
                    out.add((t,y,layer,seq))
    return sorted(out)


class Structure:
    def __init__(self, vertex):
        t,y,layer,seq = vertex
        self.t, self.y, self.layer = t,y,layer
        self.seq = seq
        # y_j has layer i, coordinate offset u_j from its site.
        def high(j):
            return seq[RANGE+j+1]-seq[RANGE+j]
        self.high = high
        first, last = -int(high(-1)), int(high(0))
        assert last-first <= 1
        blocks = [(first,last)]
        sides = [[],[]]
        for _ in range(STEPS):
            lo = first-1
            first = lo-high(lo-1)
            hi = last+1
            last = hi+high(hi)
            sides[0].append((first,lo))
            sides[1].append((hi,last))
        self.blocks = blocks+sides[0]+sides[1]
        for u,v in self.blocks:
            assert not high(u-1) and not high(v)
            assert u == v or u+1 == v and high(u)
        # Variables are W_i at y_j and W_{-i} at -y_j, plus a zero vertex.
        points = []
        for sign in (1,-1):
            for j in range(first-1,last+2):
                i = layer+j
                off = y+shift(t,i)-seq[j+RANGE]*W
                assert 0 <= off <= W
                points.append((sign*i % 5, off if sign==1 else W-off))
        self.points = points
        count = len(points)
        def p(j):
            return j-first+1
        def r(j):
            return count//2+p(j)
        self.terms = [(p(v),p(u-1),r(u),r(v+1),(v-u)*J)
                      for u,v in self.blocks]
        self.zero = count
        bounds = []
        for i,off in points:
            start = shift(t,i)
            end = W-shift(t,i+1)+start
            bounds.append((min(J,max(0,off-end+J)),min(J,off)))
        self.bounds = bounds
        # d[i,j] is the upper bound on w_i - w_j from the lift.
        edges = []
        for a,(i,u) in enumerate(points):
            for b,(j,v) in enumerate(points):
                dist = max(0,u-v+shift(t,i+(j-i)%5)-shift(t,i))
                if a!=b and dist < bounds[a][1]-bounds[b][0]:
                    edges.append((a,b,dist))
        self.edges = edges

    def coefficients(self, vector):
        return [vector[p]-vector[q]+vector[r]-vector[s]+2*d
                for p,q,r,s,d in self.terms]

    def vector(self, data):
        assert len(data) == self.zero
        assert all(type(x)==int and 0 <= x <= SCALE for x in data)
        # Maximal lower extension of the approximate suggestions clipped to bounds.
        x = [min(b,max(a,v*W//SCALE)) for v,(a,b) in zip(data,self.bounds)]
        y = x.copy()
        for i,j,d in self.edges:
            y[j] = max(y[j],x[i]-d)
        assert all(a <= z <= b for (a,b),z in zip(self.bounds,y))
        assert all(y[i]-y[j] <= d for i,j,d in self.edges)
        c = self.coefficients(y)
        assert min(c) >= 0 and max(c) <= 2*E
        return c

    def calibrate(self):
        """Analytic three-test region. Read layers 1 and 4 in opposite orders."""
        if self.t > CUT or self.layer not in (1,4):
            return False,False
        r = ((self.y+E if self.layer == 4 else -self.y)-self.t) % W
        if not E-2*self.t <= r <= W//2-self.t:
            return False,False
        j = 1 if self.layer == 4 else -1
        left,right = self.blocks[1],self.blocks[STEPS+1]
        if j == -1:
            left,right = (-right[1],-right[0]),(-left[1],-left[0])
        if (self.blocks[0] != (0,0) or right != (1,1)
             or not (left == (-1,-1) or
                     (left == (-2,-1) and r == E-2*self.t))):
            return False,False
        return j==1,j==-1


def special(box,cal):
    if len(box)<4:
        return False
    for i in (0,1):
        if (cal[i] and box[i][0]*100 >= 31*B and box[i][1]*100 <= 35*B
                and box[1-i][0]*100 >= 21*B and box[1-i][1]*100 <= 25*B
                and box[2][1]*100<=B and box[3][1]*100<=B):
            return True
    return False


def split(box,op):
    if op==0:
        assert len(box)<2*STEPS
        yield box+[(0,v) for _,v in box[-2:]]
        return
    idx = op-1
    assert 0 <= idx < len(box)
    u,v=box[idx]
    assert u<v and (u+v)%2==0
    for x in [(u,(u+v)//2),((u+v)//2,v)]:
        row=box.copy()
        row[idx]=x
        for j in range(idx+2,len(box),2):
            row[j]=(row[j][0],min(row[j][1],x[1]))
        for j in range(idx-2,-1,-2):
            row[j]=(max(row[j][0],x[0]),row[j][1])
        if all(a<=b for a,b in row):
            yield row


def corners(box):
    sides=[]
    for bd in (box[::2],box[1::2]):
        endpoints=sorted({w for pair in bd for w in pair})
        sides.append([p for p in product(*[[x for x in endpoints if a<=x<=b] for a,b in bd])
                     if all(x>=y for x,y in zip(p,p[1:]))])
    for x,y in product(*sides):
        yield [u for pair in zip(x,y) for u in pair]
