"""Exact checks of LinearSlits and the localized horizontal test.

No numerical cutoff on list length. For each finite height grid, all possible
nonincreasing lists are covered by unbounded integer knapsack.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm


def grid(m, p):
    a, h = Q(m-p, m), Q(p, m)
    ell = a*h
    def price(z):
        if 2*z > 1:
            return Q(1,2)-price(1-z)
        return max(z*z, a*z)
    def clock(z):
        z = min(z, Q(1,2))
        if z <= ell:
            return Q(0)
        if z <= a:
            return h*(1-ell/z)
        return 2*z*(1-z)-ell
    z = [Q(i, m) for i in range(m+1)]
    P = [price(t) for t in z]
    L = [clock(t) for t in z]
    bonus = [a*t-t*t/h if t <= ell else Q(0) for t in z]
    E = 1+h*h
    unit = lcm(*(x.denominator for x in P+L+bonus+[E, a/m]))
    scale = lambda x: int(x*unit)
    A = [scale(v) for v in P]
    for i in range(m+1):
        if i:
            assert A[i]-A[i-1] >= scale(a/m)
        for j in range(i+1):
            assert A[i] >= A[j]+A[i-j]
    B = [A[i]-scale(bonus[i]) for i in range(m+1)]
    W = [B[i]+scale(L[-1]-L[m-i]) for i in range(m+1)]
    assert min(W) >= 0
    demand = m*m+p*p
    limit = scale(E)
    dp = [0]+[10*limit]*demand
    minimum = 10*limit
    for y in range(1, m+1):
        c = y*y
        for j in range(1, demand+1):
            dp[j] = min(dp[j], W[y]+dp[max(0, j-c)])
        for x in range(y, m+1):
            val = W[x]+B[y]+max(0, scale(L[y]-L[m-x]))
            minimum = min(minimum, val+dp[max(0, demand-c-x*x)])
    assert minimum == limit, (m, p)


def constants():
    def lower_sqrt(x):
        base = 10**13
        return Q(isqrt(x.numerator*base*base//x.denominator), base)
    h = lower_sqrt(Q(29130, 100000))
    for d, goal in [(0, Q(1314, 100000)), (Q(16, 10000), Q(2212, 100000))]:
        S = lower_sqrt(Q(1, 3))-2*d
        assert (1-S)*2 < 1  # derivative numerator <= 2(1-S)-1
        assert ((1+h*h)*(1-S)-h)/(1-h) < goal


def horizontal():
    # Directly sum wall terms and differences, maximizing over all 0 <= q <= 1.
    # A positive horizontal gap means its q must be zero.
    count = 0
    for U in product(range(3), repeat=6):
        neg = sum(max(0, x-y) for x, y in zip(U, U[1:]))
        for chi in [(2, 2, 2, 2, 2, 2), (0, 1, 2, 2, 1, 0),
                    (2, 2, 2, 2, 1, 0), (0, 2, 2, 2, 2, 2)]:
            for k in range(6):
                if chi[k] != 2:
                    continue
                w = [c*(z-U[k]) for c, z in zip(chi, U)]
                val = max(w[0], 0)+max(-w[-1], 0)
                val += sum(max(0, w[i+1]-w[i]) for i in range(5) if U[i+1] <= U[i])
                assert val <= 2*neg
                count += 1
    return count


if __name__ == '__main__':
    constants()
    pairs = [(m,p) for m in range(6, 34, 2) for p in range(m//2, m)]
    for pair in pairs:
        grid(*pair)
    print("price grids", len(pairs), "horizontal tests", horizontal())
