"""Exact checks for PairedProgram.md.

The sparse calculations use actual Pell grids.  The small programs use
synthetic input.  SciPy only proposes witnesses.  Check all inequalities
and primal-dual equality independently over fractions.
"""
from fractions import Fraction as F
from math import gcd
from random import Random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

assert __debug__


def paired_grid(b, h, exponent):
    M, k = b, h
    for _ in range(exponent):
        M, k = 2*M+3*k, M+2*k
    N = 2*M*k
    assert gcd(M, k) == 1 and 3*k*k-M*M == 3*h*h-b*b
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    assert (T*T-1) % N == (T*Z-Z) % N == 0
    return M, k, N, T, Z


def row_check(b, h, exponent, R):
    M, k, N, T, Z = paired_grid(b, h, exponent)
    m = h//2
    p = -pow(b-h, -1, h) % h
    E = h*Z-p*N
    c = Z//2-E//5
    c2 = -1-c-(m-1)*T
    centers = {(x+i*T) % N for x in (c, c2) for i in range(m)}
    assert len(centers) == h and E > 1000*(h+R)
    # Integer core, one uniform weight and 41 at a selected offset.
    profile = [i % (2*R+1)-R for i in range(m)]
    mass = 41+2*R+1
    A, atom = set(), {}
    for x, offsets in ((c, profile), (c2, [-t for t in reversed(profile)])):
        for i in range(-1, m):
            for j in range(-R, R+1):
                I = (x+i*T+j) % N
                assert I not in A
                A.add(I)
                if i >= 0:
                    atom[I] = 1+41*(offsets[i] == j)

    assert A == {(-I-Z) % N for I in A}
    TA = {I*T % N for I in A}
    assert not A & TA
    assert all(atom[N-1-I] == w for I, w in atom.items())

    def label(I, L, weights=atom):
        return sum(w for j, w in weights.items() if (j-I) % N < L)-mass*p

    base = dict.fromkeys(centers, mass)
    for i in A | TA | {(I+1-v) % N for I in atom for v in (0, T, Z)}:
        assert label(i, T, base) in (0, mass)
        assert label(i, Z, base) in (0, mass)
        if i not in A:
            assert label(i, T) == label(i, T, base)
            assert label(i, Z) == label(i, Z, base)
        else:
            assert label(i, Z) + label(i*T, Z) >= 1

    changes = {}
    prescribed = {}
    n_rows = n_partial = 0
    for x, offsets in ((c, profile), (c2, [-t for t in reversed(profile)])):
        for j in range(1-R, R+1):
            u = [0]+[j+R+41*(j > v) for v in offsets]+[mass]
            diffs = [a-b for a, b in zip(u[1:], u)]
            total = mass**2-sum(t*t for t in diffs)
            cumsum = 0
            for step, d in enumerate(diffs):
                I = (T*(x+j)+step-1) % N
                assert I not in centers and I not in prescribed
                assert label(T*I, T) == d
                prescribed[I] = d*(mass-d)
                # Change from individual to constant, scaled by m+1.
                cumsum += total-(m+1)*prescribed[I]
                if step < m:
                    v = (I+1) % N
                    assert v in TA and (v-Z) % N in TA
                    assert v not in changes
                    changes[v] = cumsum
                    n_partial += 1
            assert cumsum == 0
            n_rows += 1
    assert all(prescribed[N-1-I] == w for I, w in prescribed.items())
    assert all(changes[-I % N] == -v for I, v in changes.items())
    return n_rows, n_partial, len(A)


def solve(objective, rows):
    n = len(objective)
    items = [(i, j, float(x)) for i, (row, _) in enumerate(rows)
             for j, x in row.items()]
    ri, rj, coeff = zip(*items)
    a = coo_matrix((coeff, (ri, rj)), shape=(len(rows), n)).tocsr()
    b = np.array([float(t) for _, t in rows])
    out = linprog(np.array(objective, dtype=float), A_ub=a, b_ub=b,
                  bounds=(None, None), method="highs-ds")
    assert out.success

    def rational(t):
        return F(float(t)).limit_denominator(10**6)

    x = list(map(rational, out.x))
    y = list(map(rational, out.ineqlin.marginals))
    assert len(x) == n and len(y) == len(rows)
    sums = [F(0)]*n
    dual = F(0)
    for (row, rhs), w in zip(rows, y):
        assert w <= 0
        assert sum(x[j]*v for j, v in row.items()) <= rhs
        dual += w*rhs
        for j, v in row.items():
            sums[j] += w*v
    assert sums == objective
    assert dual == sum(a*b for a, b in zip(x, objective))
    return -dual


def small(M, k, c, fees, q):
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    sites = (c, N-1-c)
    counts = [sum((j-I) % N < Z for j in sites) for I in range(N)]
    assert max(counts) == 1+min(counts)
    low = {I for I in range(N) if counts[I] == min(counts)}
    assert low == {(-I-Z) % N for I in low}
    assert T*T % N == 1
    objective = [F(0)]*N+[-1]
    req = []
    K = 30
    for j in range(N+1):
        req.extend([({j: 1}, K), ({j: -1}, K)])
    for I in range(N):
        if I not in sites:
            req.append(({N: 1, I: N, (I+1) % N: -N}, N*q*fees[I]))
    for I in low:
        objective[(I+Z) % N] += F(7, N)
        objective[I] -= F(7, N)
    stronger = req.copy()
    for I in low:
        stronger.append(({I: 1, (I+Z) % N: -1}, 0))
        J = T*I % N
        if J not in low or I > J or (I+1) % M == 0:
            continue
        pair = {}
        for w in (I, J):
            pair[w] = pair.get(w, 0)+1
            v = (w+Z) % N
            pair[v] = pair.get(v, 0)-1
        req.append((pair, 0))
    v, w = solve(objective, req), solve(objective, stronger)
    assert v >= w
    return v, w


def main():
    totals = [0, 0, 0]
    grids = 0
    for b, h in ((5, 4), (19, 12), (47, 28), (61, 36)):
        for j in (8, 10, 13):
            for R in (1, 3):
                counts = row_check(b, h, j, R)
                totals = [a+b for a, b in zip(totals, counts)]
                grids += 1
    print("profiles, groups, interior samples, starts:", grids, *totals)
    rng = Random(809)
    cases = strict = bends = 0
    for M, k in ((7, 4), (9, 5), (12, 7), (16, 9)):
        N = 2*M*k
        for _ in range(6):
            c = N//4-1
            fees = [0]*N
            for _ in range(6):
                i = rng.randrange(N//2)
                fees[i] = fees[N-1-i] = rng.randrange(-1, 4)
            vals = [small(M, k, c, fees, q) for q in (F(0), F(1, 2), F(1))]
            for u, v, w in zip(*vals):
                assert 2*v >= u+w
                bends += 2*v > u+w
            cases += 2*len(vals)
            strict += sum(v > w for v, w in vals)
    print("exact programs, strict relaxations, strict chords:", cases, strict, bends)


if __name__ == "__main__":
    main()
