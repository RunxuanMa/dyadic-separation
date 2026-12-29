"""Check the two orders, the dual program and its cut representation.

For synthetic diagonal fees on Pell grids, SciPy proposes witnesses.
All tests of optimality, lifts, heights and paired deficits are exact.
"""
from fractions import Fraction as F
from random import Random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

assert __debug__


def grid(b, h, exponent):
    q = b-h
    p = -pow(q, -1, h) % h
    c = (q*p+1)//h
    M, k = b, h
    for _ in range(exponent):
        M, k = 2*M+3*k, M+2*k
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    E, ell = h*Z-p*N, c*N-q*Z
    assert T*T % N == 1 and T*Z % N == Z and ell > 2*E
    # A(i) is the first integer vertex time after the left midpoint.
    def left(i):
        num = E*(2*i+1)
        return -(num//(2*h)) + int(num % (2*h) == 0 and i % h >= h//2)

    def right(i):
        return ell+left(i-q)

    def index(i, n):
        return ((2*i+1)*(Z//2)+n) % N

    sites, low, coord = set(), set(), {}
    for i in range(h):
        assert left(i+h) == left(i)-E and right(i) > left(i)
        sites.add(index(i, left(i)-1))
        for n in range(left(i), right(i)):
            I = index(i, n)
            assert I not in coord
            coord[I] = i, n
            if n < right(i+1):
                low.add(I)
    assert len(coord) == N
    assert sites == {N-1-I for I in sites}
    assert low == {(-I-Z) % N for I in low}
    assert all(index(i+1, n) == (I+Z) % N for I, (i, n) in coord.items())
    return M, N, E, T, Z, left, right, index, sites, low, coord


def check(b, h, exponent, seed, ratio):
    M, N, E, T, Z, A, B, label, sites, low, coord = grid(b, h, exponent)
    W = E*ratio//4
    assert min(B(i+1)-A(i) for i in range(h)) > W
    eligible = {I for I in low if (I+1) % M and I*T % N in low}
    rng = Random(seed)
    fees = [0]*N
    for _ in range(2*h):
        j = rng.randrange(N//2)
        fees[j] = fees[N-1-j] = rng.randrange(-5, 4)

    # Scale alpha and lambda by N/G.  The final primal coordinate is beta/N.
    objective = [0]*N+[-W*E]
    rows, diag, pairs = [], {}, {}
    for I in range(N):
        if I in low:
            objective[I] -= 1
            objective[(I+Z) % N] += 1
        if I not in sites:
            diag[I] = len(rows)
            rows.append(({I: 1, (I+1) % N: -1, N: 1}, -fees[I]))
        J = T*I % N
        if I not in eligible or I > J:
            continue
        part = {}
        for w in (I, J):
            part[w] = part.get(w, 0)+1
            v = (w+Z) % N
            part[v] = part.get(v, 0)-1
        pairs[I] = len(rows)
        rows.append((part, 0))
    ri, rj, val = zip(*[(i, j, t) for i, (r, _) in enumerate(rows)
                       for j, t in r.items()])
    mat = coo_matrix((val, (ri, rj)), shape=(len(rows), N+1)).tocsr()
    result = linprog(objective, A_ub=mat, b_ub=[t for _, t in rows],
                     bounds=(None, None), method="highs-ds")
    assert result.success

    def rat(t):
        return F(float(t)).limit_denominator(10**6)

    x = list(map(rat, result.x))
    dual = [-rat(t) for t in result.ineqlin.marginals]
    assert min(dual) >= 0
    for j, (row, rhs) in enumerate(rows):
        slack = rhs-sum(x[i]*v for i, v in row.items())
        assert slack >= 0 and dual[j]*slack == 0
    D = [dual[diag[I]] if I in diag else F(0) for I in range(N)]
    L = [F(0)]*N
    for I, j in pairs.items():
        L[I] += dual[j]
        L[I*T % N] += dual[j]
    assert sum(D) == W*E
    assert all(L[I] == L[T*I % N] for I in range(N))
    v = [int(I in low)-L[I] for I in range(N)]
    assert all(D[I]-D[I-1] == v[I]-v[I-Z] for I in range(N))
    assert sum(a*z for a, z in zip(x, objective)) == sum(
        a*z for a, z in zip(D, fees))

    # On the smaller grids independently solve the flow equations (7).
    if N < 1000:
        arcs = []
        def arc(a, b, j):
            arcs.extend(((a, j, 1), (b, j, -1)))
        for I in range(N):
            arc(I, (I+1) % N, I)
            arcs.append((N, I, 1))
            arc(I, (I+Z) % N, N+1+I)
            arcs.append((N+1+I, N+1+I, 1))
            arcs.append((N+1+I, N+1+T*I % N, -1))
        ri, rj, val = zip(*arcs)
        eq = coo_matrix((val, (ri, rj)), shape=(2*N+1, 2*N+1)).tocsr()
        rhs = [int(I in low)-int((I-Z) % N in low) for I in range(N)]
        rhs += [W*E]+[0]*N
        zero, pos = (0, 0), (0, None)
        bounds = [zero if I in sites else pos for I in range(N)]
        bounds += [zero]+[pos if I in eligible else zero for I in range(N)]
        cut = linprog([-t for t in fees]+[0]*(N+1), A_eq=eq, b_eq=rhs, bounds=bounds,
                      method="highs-ipm")
        assert cut.success
        d = list(map(rat, cut.x[:N]))
        l = list(map(rat, cut.x[N+1:]))
        assert min(d) >= 0 and sum(d) == W*E and min(l) >= 0
        assert all(not d[I] for I in sites)
        assert all(l[I] == l[T*I % N] and (not l[I] or I in eligible)
                   for I in range(N))
        assert all(d[I]-d[I-1]+l[I]-l[I-Z] == rhs[I] for I in range(N))
        assert sum(a*z for a, z in zip(d, fees)) == sum(
            a*z for a, z in zip(D, fees))

    # Recover U on all the midpoints in each low time interval.
    def alpha(i, n):
        return D[label(i, n)] if A(i) <= n < B(i)-1 else F(0)

    def values(i, n):
        if n < A(i):
            return F(0)
        if n >= B(i+1)-1:
            return F(W)
        return u[i % h, n+(i//h)*E]

    u = {}
    for i in range(h):
        run = F(0)
        for n in range(A(i), B(i+1)):
            u[i, n-1] = run
            run += 1-L[label(i, n)]
            assert 0 <= run <= W
        assert run == W
    totals = [F(0)]*E
    for I, (i, n) in coord.items():
        assert values(i, n)-values(i-1, n) == alpha(i, n) == D[I]
        assert values(i, n)-values(i, n-1) == v[I]
        totals[n % E] += D[I]
    assert min(totals) == max(totals) == W

    # In step units the height slice for cut n has endpoints
    # U_i(t_n)-n-1/2 and U_i(t_{n-1})-n+1/2.
    cuts = nonself = 0
    for I in low:
        i, n = coord[I]
        lo = values(i, n)-F(2*n+1, 2)
        hi = values(i, n-1)-F(2*n-1, 2)
        assert hi-lo == L[I]
        if lo == hi:
            continue
        assert I in eligible
        assert W-B(i+1)+F(1, 2) <= lo < hi <= F(1, 2)-A(i)
        assert -F(2*n+1, 2) <= lo and hi <= W-F(2*n-1, 2)
        cuts += 1
        nonself += T*I % N != I
    return N, cuts, nonself


if __name__ == "__main__":
    checks = [(5, 4, 1, i, 6+i % 4) for i in range(6)]
    checks.append((19, 12, 1, 3, 7))
    counts = [check(*args) for args in checks]
    print("programs, samples, positive cuts, non-self cuts:",
          len(checks), *map(sum, zip(*counts)))
