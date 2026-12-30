"""Exact regression checks for WorkRoutes.md, in (x,y*sqrt(3)) coordinates."""
from fractions import Fraction as F
from itertools import product


def dot(u, v):
    return u[0]*v[0] + 3*u[1]*v[1]


def sub(u, v):
    return (u[0]-v[0], u[1]-v[1])


def scale(c, v):
    return (c*v[0], c*v[1])


def norm2(u):
    return dot(u, u)


def near(x):
    i, j = int(2*x[0]), int(2*x[1])
    cand = ((F(a, 2), F(b, 2))
            for a in range(i-3, i+4) for b in range(j-3, j+4)
            if (a-b) % 2 == 0)
    return min(cand, key=lambda p: norm2(sub(x, p)))


def positive(x):
    return max(0, x)


def two_ends():
    count = 0
    # All integer endpoint work pairs with non-positive sum.
    for a, b in product(range(-30, 31), repeat=2):
        if a+b <= 0:
            assert positive(a)-positive(b) >= a
            assert positive(b)-positive(a) >= b
            assert positive(a)*positive(b) == 0
            count += 1
    print(count, "signed incidence checks")


def chain(turn, jitter):
    # Approximate the primitive chord from ChainAnchors, but individual
    # steps and the endpoint perturbations here are all rational.
    r = 10*turn+1
    n = 3*(r*r-1)//4
    t = F(r, 4*n-1)
    d = (F(1-3*t*t, 1+3*t*t), F(2*t, 1+3*t*t))
    assert norm2(d) == 1
    target = (F(2*n-1, 2), F(r, 2))
    start = scale(F(1, 2), sub(target, scale(n, d)))
    x = [sub(scale(i, d), scale(-1, start)) for i in range(n+1)]
    p = list(map(near, x))
    v = list(map(sub, x, p))
    sq = list(map(norm2, v))
    lo = max(sq[0], sq[-1])
    assert 0 < lo < F(1, 9) < max(sq)
    weight = [1+F(jitter*((17*i) % 13), 10**10) for i in range(n)]
    right = [weight[i]*dot(d, v[i]) for i in range(n)]
    left = [-weight[i]*dot(d, v[i+1]) for i in range(n)]
    c = [a+b for a,b in zip(right, left)]
    for i in range(n):
        assert c[i] == weight[i]*(dot(d, sub(p[i+1],p[i]))-1)
        if max(sq[i:i+2]) <= F(1, 9):
            assert c[i] == -weight[i]*norm2(sub(v[i], v[i+1]))/2
    W = right[0]+left[-1]
    # R_i = 1.  Changing the loads introduces a small nonzero body force.
    err = [0]+[abs(weight[i]-weight[i-1]) for i in range(1, n)]+[0]
    eps = sum(err)
    assert W > 2*eps
    assert sum(c) == W + sum((weight[i]-weight[i-1])*dot(d, v[i])
                            for i in range(1, n))
    a = next(i for i in range(n+1) if sq[i] > F(1, 9))
    b = next(i for i in reversed(range(n+1)) if sq[i] > F(1, 9))
    assert positive(min(right[:a]))+positive(min(left[b:])) >= W-eps
    levels = sorted({lo,F(1, 9)} | {z for z in sq if lo < z < F(1, 9)})
    last = []
    for h2 in levels:
        high = [u > h2 for u in sq]
        entering = sum(positive(right[i]) if high[i+1] else positive(left[i])
                       for i in range(n) if high[i] != high[i+1])
        assert entering >= W-eps
        roots = [i for i in range(1, n) if high[i] and not high[i-1]]
        ends = [i for i in range(1, n) if high[i] and not high[i+1]]
        assert len(roots) == len(ends)
        now = []
        for i,j in zip(roots, ends):
            q = sum(c[i-1:j+1])
            flux = right[i-1]+left[j]
            B = q-sum(err[i:j+1])
            assert B <= flux
            assert q-flux == sum((weight[k]-weight[k-1])*dot(d,v[k])
                                 for k in range(i,j+1))
            # A nontrivial test assignment in the box, throughout this component.
            change = sum((weight[k]-weight[k-1])*dot(d, v[k])/2
                         for k in range(i,j+1))
            assert B <= q-change
            now.append((i,j,B))
        assert sum(u for _,_,u in now) >= W-2*eps
        for i,j,B in last:
            assert B <= sum(u for a,b,u in now if i<=a<=b<=j)
        last = now
    print(n, "steps,", len(levels), "levels, body nonzero =", bool(eps))


if __name__ == "__main__":
    two_ends()
    for k in (1, 2):
        for j in (0,1):
            chain(k, j)
    assert 90+7*10 < 165
