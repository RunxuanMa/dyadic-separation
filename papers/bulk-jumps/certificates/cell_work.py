"""Exact independent checks for CellWork (5), (7), (8) and LogOpenings.

No optimality is assumed. Integrate a quadratic pressure on rational clipped
Voronoi cells. Normal times line element is rational in oriented coordinates.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(85983)


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def blend(a, b, t):
    return tuple(x + t * (y - x) for x, y in zip(a, b))


def edges(poly):
    return zip(poly, poly[1:] + poly[:1])


def clip(poly, u, d):
    result = []
    for a, b in edges(poly):
        x, y = dot(u, a) - d, dot(u, b) - d
        if x <= 0:
            result.append(a)
        if x * y < 0:
            result.append(blend(a, b, Q(x) / (x - y)))
    return result


def pressure(a):
    x, y = a
    return 2 + 3*x + 5*y + 7*x*x + 4*x*y + 11*y*y


def cell_test(pts, width, height):
    box = [(0, 0), (width, 0), (width, height), (0, height)]
    v = [(rng.randint(-29, 29), rng.randint(-29, 29)) for _ in pts]
    faces = {}
    area = wall = rhs = pair = nfaces = 0
    for i, x in enumerate(pts):
        poly = box
        for j, y in enumerate(pts):
            if i != j:
                poly = clip(poly, sub(y, x), Q(dot(y, y)-dot(x, x), 2))
        for a, b in edges(poly):
            assert a != b
            # integrate grad(p) by triangulation from (0,0)
            mass = Q(det(a, b), 2)
            area += mass
            cx, cy = [Q(z+t, 3) for z, t in zip(a, b)]
            rhs -= mass * dot((3+14*cx+4*cy, 5+4*cx+22*cy), v[i])
            dx, dy = sub(b, a)
            norm = dy, -dx
            avg = Q(pressure(a) + 4*pressure(blend(a, b, Q(1, 2))) + pressure(b), 6)
            if (dx == 0 and a[0] in (0, width)) or (dy == 0 and a[1] in (0, height)):
                wall -= dot(norm, v[i]) * avg
            elif (b, a) in faces:
                j = faces.pop((b, a))
                direction = sub(pts[j], x)
                assert det(norm, direction) == 0 and dot(norm, direction) > 0
                pair += avg * dot(norm, sub(v[j], v[i]))
                nfaces += 1
            else:
                assert (a, b) not in faces
                faces[a, b] = i
    assert not faces and area == width * height and pair + wall == rhs
    return nfaces


def wall_test(k, steps):
    # Inward x, tangential coordinate sqrt(3)*y. Use the same velocity units.
    seq = [(rng.randint(-80, 80), rng.randint(-80, 80)) for _ in range(2*k+1)]
    q = [Q(rng.randint(1, 1000), 37) for _ in range(k)]
    weight = [q[i] * min(Q(i, steps), Q(k-1-i, steps), 1) for i in range(k)]
    raw = transfer = 0
    for i in range(k):
        a, m, b = seq[2*i:2*i+3]
        d1 = Q(m[0]-a[0]+3*(m[1]-a[1]), 2)
        d2 = Q(m[0]-b[0]-3*(m[1]-b[1]), 2)
        raw += q[i]*m[0]
        val = d1+d2+Q(a[0]+b[0], 2)
        assert val - Q(3*(b[1]-a[1]), 2) == m[0]
        transfer += (q[i]-weight[i])*m[0] + weight[i]*val
    transfer += sum(Q(3, 2)*(p-r)*a[1] for a,p,r in zip(
                    seq[::2], weight+[0], [0]+weight))
    assert transfer == raw


def fractional_test():
    # Optimise the equivalent continuous knapsack both ways.
    s = [rng.randint(1, 6) for _ in range(5)]
    w = [rng.randint(2, 7) for _ in s]
    v = [rng.randint(1, 75) for _ in s]
    H = 3
    cost = [x*y for x,y in zip(s,w)]
    gain = [y*max(0,z-H*x) for x,y,z in zip(s,w,v)]
    cap = rng.randint(0, sum(cost)+1)
    avail = cap
    greedy = 0
    for i in sorted(range(5), key=lambda j: Q(v[j],s[j]), reverse=True):
        a = min(cost[i], avail)
        greedy += Q(a, cost[i]) * gain[i]
        avail -= a
    optimum = 0
    for mask in product((0,1), repeat=5):
        left = cap - sum(p*q for p,q in zip(mask,cost))
        if left < 0:
            continue
        full = sum(p*q for p,q in zip(mask,gain))
        optimum = max(optimum, full)
        for i, used in enumerate(mask):
            if not used:
                optimum = max(optimum, full+min(1,Q(left, cost[i]))*gain[i])
    assert optimum == greedy


if __name__ == "__main__":
    faces = count = 0
    for k in range(2, 7):
        for _ in range(4):
            # Include co-circularities, exact corners and local removals.
            pts = list(product(range(0, k*4+1, 4), repeat=2))
            faces += cell_test(pts, k*4, k*4)
            pts = rng.sample(pts, len(pts)*2//3)
            pts = [tuple(u if u in (0,k*4) else u+Q(rng.randint(-8,8),10)
                         for u in x) for x in pts]
            faces += cell_test(pts, k*4, k*4)
            count += 2
    for k, steps in product(range(1, 61), range(1, 18)):
        wall_test(k, steps)
    for _ in range(600):
        fractional_test()
    print("exact checks passed:", count, "diagrams,", faces, "shared faces,",
          60*17, "wall chains, 600 allocation tests")
