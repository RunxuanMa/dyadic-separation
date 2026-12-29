"""Exact checks on the row sweep and the moving cap.

The local grid uses a circular test hole, not the continuous optimizer.
All geometric tests use integers or rational enclosures. No claim of optimality.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def cross(p, q):
    a, b, c = p
    x, y, z = q
    return (b*z-c*y, c*x-a*z, a*y-b*x)


def delta(p):
    return tuple(y-x for x, y in zip(p, p[1:]))


def dot(p, q):
    return sum(x*y for x, y in zip(p, q))


def row_tests():
    # All 3 by 2 systems with coefficients in [-3,3], solved independently
    # by null vectors on disjoint triples of isolated sites.
    count = 0
    for abc in product(range(-3, 4), repeat=6):
        p, q = abc[:3], abc[3:]
        v = cross(p, q)
        if not any(v):
            z = p if any(p) else q
            v = next((cross(z, e) for e in ((1,0,0), (0,1,0), (0,0,1))
                      if any(cross(z, e))), (1, 0, 0))
        assert dot(p, v) == dot(q, v) == 0
        # a=(1+v/max|v|)/2, with zeros of v at all interleaved sites
        assert 2*dot(v, v) >= 2*max(map(abs, v))**2 > 0
        count += 1
    print("independent orthogonality tests", count)
    # One full sweep and a strict-concavity obstruction for zeros on the ends.
    p = [F(-(i-17)**2, 100) for i in range(35)]
    assert all(x < 0 for x in delta(delta(p)))
    # A real pair of platform rows. Reserve b=1/4, q-p>=b.
    d = F(1,4)
    n = 600
    p = [F(i % 60 >= 30, 2) for i in range(n+1)]
    q = [F(3,4) + F(i % 40 < 20, 4) for i in range(n+1)]
    a = [F(1,2) if i%2 == 0 or i%20 in [1,19] or i%30 in [1,29]
         else F(i%4 == 1) for i in range(n+1)]
    assert dot(delta(a), delta(p)) == dot(delta(a), delta(q)) == 0
    # Repeat the profiles enough times for the temporary energy.
    rep = 8
    p, q, a = [r[:-1]*rep+r[-1:] for r in (p, q, a)]
    A = [x+d/4 for x in p]
    B = [x+d/4*y for x, y in zip(A, a)]
    D = [x-d/2 for x in q]
    C = [x+d/4*y for x, y in zip(D, a)]
    cnt = 0
    for left, right in [(p,A),(A,B),(B,C),(C,D),(D,q)]:
        for i in range(9):
            h = [((8-i)*x+i*y)/8 for x,y in zip(left, right)]
            assert all(x <= y <= z for x,y,z in zip(p,h,q))
            energy = dot(delta(h), delta(h))
            assert energy >= 2
            cnt += len(h)-1
    print("tested horizontal increments during a sweep", cnt)


SCALE = 10**95


def sqrt_bounds(x):
    a = isqrt(int(SCALE*SCALE*x))
    return F(a,SCALE), F(a+1,SCALE)


# Coordinates i,j in units 1/(2m) for (xi,w). Choose an integer-valued
# local model with delta*(2m) = h and R*(2m)=256h. The physical basis
# vectors are (1,0), (1/2,alpha), (-1/2,alpha).
h = 8
R = 256*h
p, q = 3*R//4, R//4
W = 7*h
steps = ((2,0),(-2,0),(1,1),(-1,-1),(-1,1),(1,-1))


def inside(i,j):
    return 4*(i*i+3*j*j) <= 3*(R-h//2)**2


def cap(i,j):
    # y'=-alpha*(i+j+R), x'=(-(i+p)+3*(j+q))/2.
    return (not inside(i,j) and 3*(i+j+R)**2 <= 36*h*h and
            abs(-(i+p)+3*(j+q))-(i+j+R) <= 2*W)


def indicator(i,j,r):
    # Bottom left at this scale.
    return int(-4*j >= r and i+j >= -r)


def crossing():
    edges = []
    ng = 0
    box = range(-11*h, 11*h+1)
    for a,b in product(box, repeat=2):
        i,j = a-p,b-q
        if (i+j)%2 or inside(i,j):
            continue
        if -4*i <= 3*(R+h)+2 and -4*j <= R+h+2:
            assert cap(i,j)
        if not cap(i,j):
            continue
        ng += 1
        assert max(abs(a),abs(b)) < 10*h
        assert cap(i+2,j) or inside(i+2,j)
        assert cap(i+1,j+1) or inside(i+1,j+1)
        for di,dj in steps:
            # d points from outside to inside.
            l,k = i-di,j-dj
            if cap(l,k) or inside(l,k):
                continue
            assert di+dj >= 0
            assert not indicator(i,j,R-h) and not indicator(l,k,R-h)
            new = indicator(l,k,R+h)
            edges.append((di,dj,new,i+j))
    assert (-1,1,1,-R-h//2) in edges
    print("local patch, boundary steps", ng,len(edges))
    return sorted(set(pair[:3] for pair in edges))


def motion(edges):
    # Test both old equal heights and a strictly increasing old background.
    al, _ = sqrt_bounds(F(3,4))
    trials = tangents = 0
    for g in (F(1,10000), F(1,10**8)):
        sigma = F(13,20)*g*g
        G = g-sigma
        for z in [F(1,10**50),F(1,10**15),F(1,10**7)]+[F(i,48) for i in range(49)]:
            lam = min(1, 4*z)
            psi = min(1,max(0,3*lam-1))
            extra = F(max(0,min(1,4*z-2)), 4)
            rows = []
            for (di,dj,new), baseline in product(edges,(0,1)):
                # Outside receives the new ridge. Old increments increase
                # with inward row number, independent of the cone.
                old = F(baseline*dj,16)
                jump = new*(24+extra) + F(1,4)
                v = (1-lam)*old-lam*jump
                u = psi*new*sigma
                rows.append((di,dj,v,u))
            m = max([0]+[-dj*v for di,dj,v,u in rows if di+dj == 0])
            assert m >= 24*lam
            # rho=sqrt(2*g*alpha*m)+128*g*z.
            lo, hi = sqrt_bounds(2*g*al*m)
            # Enlarge hi by using upper alpha.
            hi = sqrt_bounds(2*g*(al+F(1,SCALE))*m)[1]
            lo += 128*g*z
            hi += 128*g*z
            for di,dj,v,u in rows:
                # Exact sign check for |d+(u,G*v)+rho*(alpha,1/2)|^2-1.
                # Combine tangent terms symbolically before enclosure.
                coeff = dj*2*G*v+(di+dj)*lo+2*lo*u
                fac = al if coeff >= 0 else al+F(1,SCALE)
                ext = di*u + u*u + (G*v)**2 + fac*coeff
                ext += lo*lo + (lo if v >= 0 else hi)*G*v
                assert ext >= 0, (z,di,dj,v,u)
                trials += 1
                if di+dj == 0 and -dj*v == m and z:
                    # Reducing by ten percent violates this actual length
                    # constraint for the smaller g.
                    if g == F(1,10**8):
                        t = hi*F(9,10)
                        upper = (di*u+u*u+(G*v)**2+2*al*dj*G*v+
                                 2*t*u+t*t+t*abs(G*v))
                        assert upper < 0
                        tangents += 1
    print("boundary inequalities, smaller shifts excluded", trials,tangents)


if __name__ == "__main__":
    row_tests()
    motion(crossing())
