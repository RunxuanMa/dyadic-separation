"""Rational angle tests for InnerArc and ArcTransfer, plus a finite support audit."""
from fractions import Fraction as Q
from itertools import product


def plus(p, q):
    return p[0]+q[0], p[1]+q[1]


def minus(p, q):
    return p[0]-q[0], p[1]-q[1]


def dot(p, q):
    return p[0]*q[0]+3*p[1]*q[1]


def norm2(p):
    return dot(p, p)


def times(p, q):
    # x + i sqrt(3) y
    return p[0]*q[0]-3*p[1]*q[1], p[0]*q[1]+p[1]*q[0]


def circle(i):
    t = Q(i, 10000)
    return (1-3*t*t)/(1+3*t*t), 2*t/(1+3*t*t)


def perp(p):
    return -3*p[1], p[0]


L, R = (Q(1,2), Q(-1,2)), (Q(-1,2), Q(-1,2))
T = range(-5, 6)


def flip():
    count = 0
    for i, j in product(T, repeat=2):
        u, v = circle(i), circle(j)
        assert norm2(u) == norm2(v) == 1
        for a, b in product(T, (L,R)):
            z = times(circle(a), b)
            assert norm2(z) == 1
            assert (norm2(plus(z,minus(u,v))) < 1) == (i > j)
            assert (norm2(plus(z,minus(u,v))) == 1) == (i == j)
            count += 1
        if j > i:
            # Two projection tests. The two forward tangents are perpendicular
            # to the upper and lower unit spokes, respectively.
            x = times(u, L)
            y = times(v, L)
            px, py = perp(x), perp(y)
            gap = dot(y, px)
            assert dot(x,px) == dot(y,py) == 0
            assert gap == -dot(x,py) > 0
            assert gap*gap == 3*(1-dot(x,y)**2)
            assert norm2(minus(x,y)) == 2-2*dot(x,y)
        for a in T:
            # Monotonicity at the lower apex used in InnerArc (2).
            z = circle(a)
            f = plus(z, minus(times(v,L), times(u,L)))
            assert (norm2(f)>1) == (j>i)
            assert (norm2(f)==1) == (i==j)
    print("flip comparisons", count)


def masks():
    valid = set()
    for mask in product((0,1), repeat=6):
        ordinary = any(mask[i] and mask[j] for i,j in ((0,2),(1,2),(1,3)))
        missing = [k for k in range(3) if not mask[k] and not mask[k+1]]
        assert ordinary == (not missing)
        if missing and all(mask[k-1] and mask[k+2] for k in missing):
            assert len(missing) == 1
            valid.add(missing[0])
    assert valid == {0,1,2}
    print("contact masks", 2**6)


def interlace():
    # Left support at r measures |C_r - B_r|. Right uses the next B.
    # Enumerate all admissible actual transverse comparisons independently.
    # For a support present at the first vertex the only allowed comparisons
    # are equality (second also) or strict length increase.
    count = triples = 0
    options = {(1,0),(0,1),(1,1)}

    def admit(a, b, s, t, v):
        for e, f, w in ((a[0],b[0],s),(a[1],b[1],t)):
            if e and ((v == w) != bool(f) or v > w):
                return False
            if f and not e and v <= w:
                return False
        if s > t and a[1] and b[0]:
            return False
        return True

    for a,b,s,t,v in product(options,options,T,T,T):
        if not admit(a,b,s,t,v):
            continue
        count += 1
        assert min(s,t) <= v <= max(s,t)
        if s > t:
            # Exhaust all continuations including endpoint equalities.
            for c,r,h in product(options,T,T):
                if t > r and admit(b,c,t,r,h):
                    assert v > h
                    triples += 1
    assert triples
    print("allowed pairs and descending triples", count, triples)


if __name__ == "__main__":
    flip()
    masks()
    interlace()
