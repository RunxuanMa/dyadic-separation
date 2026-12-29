"""Finite rational checks for ConeAverage and SlipCost.

Use arbitrary signed entries, with the least nonnegative edge errors.
No linearized feasibility or optimality of the arrays is presumed.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def urn(n):
    p = [F(1)]
    for k in range(n):
        incoming = [F(0)] * (k+2)
        bias = incoming.copy()
        for r, mass in enumerate(p):
            right = mass * (r+1) / (k+2)
            for target, flux, sign in [(r, mass-right, -1), (r+1, right, 1)]:
                incoming[target] += flux
                bias[target] += sign*flux
        for r, mass in enumerate(incoming):
            assert mass == F(1, k+2)
            b = bias[r] / mass
            assert b == F(2*r-(k+1), k+1)
            assert abs(b-F(2*r-(k+1), k+3)) <= F(2, k+3)
        p = incoming


def check(rows):
    # Zero padding covers all cones used to test peaks and values.
    n = len(rows)-1
    margin = n+1
    zero = [(0, 0)] * margin
    rows = [zero + list(row) + zero for row in rows]
    width = len(rows[0])
    V = [[v for v, _ in row] for row in rows]
    a = [max(abs(w) for _, w in row) for row in rows]
    A = [sum(abs(w) for _, w in row) for row in rows]
    M = list(map(sum, V))
    H = list(map(max, V))
    e = []
    for r, s in zip(rows, rows[1:]):
        err = 0
        for i, (v, w) in enumerate(r[:-1]):
            y, z = s[i]
            u, t = s[i+1]
            err += max(0, v-w-y+z) + max(0, v+w-u-t)
        e.append(err)
    e.append(0)
    rho = [sum(F(x+y, 1+abs(k-j)) for k, (x,y) in enumerate(zip(e, a)))
           for j in range(n+1)]
    c = -min(V[0])+a[0]
    for j in range(n+1):
        assert min(V[j]) >= -c-2*rho[j]
        if j == n:
            continue
        d = [abs(x-y) for x, y in zip(V[j], V[j][1:])]
        R = M[j+1]-M[j]+e[j]
        assert 2*R >= sum(max(0, x-2*(a[j]+a[j+1])) for x in d)
        B2 = F(sum(x*x for x in d), 2)
        cut = (a[j]+a[j+1])*sum(d)
        assert B2 <= (H[j]+c+2*rho[j])*R + cut
        for l in range(1, n-j+1):
            for i in range(width-l):
                assert F(sum(V[j+l][i:i+l+1]), l+1) >= V[j][i]-2*rho[j]-a[j+l]
            rest = F(A[j]+A[j+l]+sum(e[j:j+l]), l)
            m = F(M[j+l]-M[j], l)
            assert m >= H[j]-4*rho[j]-2*a[j+l]-rest
            rhs = (M[j+1]-M[j]+m)/2 + 4*(c+rho[j]+a[j+l]+rest)
            # Stronger check before the last subadditivity of sqrt.
            assert rhs >= 0 and B2 <= rhs*rhs+cut


def sharp():
    for N in range(1, 65):
        row = [0]*N+[1]+[0]*(2*N)
        for _ in range(N):
            new = [max(x, y) for x, y in zip([0]+row, row)]
            assert sum(new)-sum(row) == 1
            assert sum((x-y)**2 for x, y in zip(row, row[1:])) == 2
            row = new
    # A bare one-step inequality can fail in the presence of W, even
    # with exact projected inequalities: two incoming slants are split.
    v = [0,2,0]
    w = [0,0,0]
    u = [0,1,1,0]
    z = [0,-1,1,0]
    for i, (v0,w0) in enumerate(zip(v,w)):
        assert u[i]-z[i] >= v0-w0
        assert u[i+1]+z[i+1] >= v0+w0
    assert sum(u) == sum(v)
    assert sum((x-y)**2 for x,y in zip(v,v[1:])) == 8


def main():
    urn(192)
    short = 0
    for a in product(range(-1, 2), repeat=8):
        check([list(zip(a[:4:2], a[1:4:2])),list(zip(a[4::2], a[5::2]))])
        short += 1
    rng = Random(228135)
    for _ in range(600):
        n, w = rng.randrange(2, 10), rng.randrange(2, 13)
        check([[(rng.randint(-20, 25), rng.randint(-2, 2))
                for _ in range(w)] for _ in range(n+1)])
    sharp()
    assert -F(1,3) + F(3,2)*F(51,100)-1+F(1,2) < 0  # SlipCost (8)
    print(f"urn=192 signed_pairs={short} multistep=600 sharp=64 split=1")


if __name__ == "__main__":
    main()
