"""Finite rational checks of ProbeFlow and ProbeWork. No optimization oracle."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def cuts():
    # Coordinates in fifths. All thresholds use strict comparisons.
    sets = [
        (10, [(0, 0), (3, 4), (6, 0), (9, 4), (0, 8), (6, 9)]),
        (10, list(product((0, 5, 10), repeat=2))),
        (8, [(0, 0), (0, 8), (8, 0), (8, 8), (4, 4)]),
    ]
    tested = ok = touches = 0
    for L, pts in sets:
        for a, b in combinations(pts, 2):
            assert sum((x-y)**2 for x, y in zip(a, b)) >= 25
        for t in range(1, L+1):
            # Both directions, and all subsets including the whole square.
            edges = []
            for i, (x, y) in enumerate(pts):
                for j, (u, v) in enumerate(pts):
                    if i == j:
                        continue
                    extra = (u-x)**2 + (v-y)**2 - 25
                    if extra < 2*t*(v-y)-t*t:
                        assert 2*(v-y) > t and abs(u-x) < 5
                        edges.append((i, j))
                    touches += extra == 2*t*(v-y)-t*t
            for sel in product(range(2), repeat=len(pts)):
                for sign in (1, -1):
                    z = [(x, y+sign*t*flag) for (x, y), flag in zip(pts, sel)]
                    walls = all(0 <= y <= L for _, y in z)
                    actual = walls and all(
                        (x-u)**2+(y-v)**2 >= 25
                        for (x, y), (u, v) in combinations(z, 2))
                    graph = walls and all(sign*(sel[i]-sel[j]) <= 0
                                          for i, j in edges)
                    assert actual == graph
                    ok += graph
                    tested += 1
    return tested, ok, touches


def work(seed):
    # A path with arbitrary sources. We test the *unnormalized*
    # virtual-work equality and the positive-part upper bound.
    rng = Random(seed)
    s = Q(rng.randrange(1, 9), 7)
    g = Q(1, rng.randrange(2, 9))
    delta = g*g*s/2
    n = rng.randrange(3, 16)
    x = [Q(rng.randrange(5), 5) for _ in range(n)]
    y = [Q(i*11+rng.randrange(2), 10) for i in range(n)]
    tau = Q(1)
    top = y[-1]+Q(1, 2)
    for i in range(n-1):
        a, b = x[i+1]-x[i], y[i+1]-y[i]
        assert a*a+b*b >= 1 and a*a+(b-tau)**2 < 1
    u = [Q(rng.randrange(-10, 11), 6) for _ in x]
    v = [Q(rng.randrange(-10, 11), 6) for _ in x]
    r = [max(Q(0), -z, z-s) for z in u]
    fx = [Q(rng.randrange(-3, 4), 20*n) for _ in x]
    fx[0] = -sum(fx[1:])
    paths = [(-1, n//2), (n//2+1, n), (0, n-1)]
    assert top-y[-1] < tau and y[0] < tau
    fy = [Q(0) for _ in x]
    w = Q(1, 5)
    vertical = bound = Q(0)
    for lo, hi in paths:
        if lo >= 0:
            fy[lo] += w
        if hi < n:
            fy[hi] -= w
        k = [Q(0) for _ in x]
        signed = positive = Q(0)
        for i in range(lo, hi):
            if i == -1:
                d = v[0]
            elif i == n-1:
                d = -delta-v[-1]
            else:
                a, b = x[i+1]-x[i], y[i+1]-y[i]
                c = a/b
                Ldot = -a*g*g*(u[i+1]-u[i])+2*b*(v[i+1]-v[i])
                d = Ldot/(2*b)
                k[i] -= c
                k[i+1] += c
            signed += d
            positive += max(d, 0)
        C = sum(map(abs, k))/2
        assert sum(k) == 0 and C <= 4*top/tau**2
        vertical += w*(signed + g*g/2*sum(a*b for a, b in zip(k, u)))
        bound += w*(positive+g*g/2*(s*C+sum(abs(a)*b for a, b in zip(k, r))))
    assert sum(fy) == sum(fx) == 0 and sum(map(abs, fy)) <= 1
    exact = sum(a*b*g*g/2-c*d for a, b, c, d in zip(fx, u, fy, v))
    assert exact == vertical+delta*w+g*g/2*sum(a*b for a, b in zip(fx, u))
    assert exact <= bound+delta+g*g/2*sum(abs(a)*b for a, b in zip(fx, r))


if __name__ == "__main__":
    print("cuts, feasible, exact touches", *cuts())
    for trial in range(1000):
        work(trial)
    print("rational signed work tests", trial+1)
