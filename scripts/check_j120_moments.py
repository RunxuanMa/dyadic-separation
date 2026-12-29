"""An integer check for the 120-site triangular mesh bound.

Run from the repository root with python3 -S -B scripts/check_j120_moments.py.
No optimizer, floating-point comparisons or external dependencies are used.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import isqrt
from pathlib import Path

from check_j120_arc import T, Z, ONE, SQ, fixed, diff, dot, I

N = 120
L = fixed(9643426471697023, 10**15)
R = fixed(2, 5)
DEN = 10**7
LABELS = [(i, j) for j in range(12) for i in range(j % 2, 20, 2)]
P = [(L/2+fixed(2*i-19, 4), L/2+SQ*(2*j-11)/4) for i, j in LABELS]


def pos_def(a):
    # Fraction-free symmetric elimination. The successive pivots before
    # division are leading principal determinants.
    n = len(a)
    prev = 1
    for i in range(n):
        pivot = a[i][i]
        assert pivot > 0
        for j in range(i+1, n):
            for k in range(j, n):
                v, rest = divmod(pivot*a[j][k]-a[i][j]*a[i][k], prev)
                assert rest == 0
                a[j][k] = v
        prev = pivot


def check_kernel(a):
    # Certify A positive definite by an approximate Cholesky factor with
    # a strictly diagonally dominant positive residual. All entries of A
    # have bounds in units of 1/T. Products below use the same scale.
    n = len(a)
    assert n == 2*N
    assert isqrt(T)**2 == T
    b = []
    for i in range(n):
        v = []
        for j in range(i):
            t = a[i][j].l-sum(x*y for x, y in zip(v, b[j]))
            v.append(t//b[j][j])
        v.append(isqrt(a[i][i].l-T//100-sum(x*x for x in v)))
        assert v[-1] > 0
        b.append(v)
    totals = [0]*n
    for i in range(n):
        for j in range(i):
            x, y = a[i][j], a[j][i]
            assert x.l == y.l and x.r == y.r
            t = sum(u*v for u, v in zip(b[i], b[j]))
            e = max(abs(x.l-t), abs(x.r-t))
            totals[i] += e
            totals[j] += e
    for i, v in enumerate(b):
        assert a[i][i].l-sum(x*x for x in v)-totals[i] > T//101
    print("positive distance kernel checked", n)


def add(out, m, x):
    out[m] = out.get(m, Z)+x


def score(max_move=lambda i, j: 2*R, diagonal=2*ONE):
    # Majorize the physical score S(P + R*z) by a local quadratic.
    out = {}
    kernel = [[Z for _ in range(2*N)] for _ in range(2*N)]
    for i in range(2*N):
        kernel[i][i] = diagonal
        add(out, (i, i), diagonal*R*R)
    for i, j in combinations(range(N), 2):
        q = diff(P[i], P[j])
        d2 = dot(q, q)
        d = d2.root()
        add(out, (), d)
        for k in range(2):
            b = R*q[k]/d
            add(out, (2*i+k,), b)
            add(out, (2*j+k,), -b)
        limit = max_move(i, j)
        assert limit.r < d.l
        r0 = d-limit
        lower = I(max(T, r0.l), max(T, r0.r))
        r = d+lower
        weight = 2*d/(r*r-limit*limit)
        t = (-q[1], q[0])
        for k in range(2):
            for l in range(2):
                a = weight*(t[k]*t[l])/d2
                kernel[2*i+k][2*j+l] = kernel[2*j+l][2*i+k] = a
                for s in (i, j):
                    add(out, tuple(sorted((2*s+k, 2*s+l))), R*R*a)
    check_kernel(kernel)
    return out


def edge(i, j):
    u, v = LABELS[i]
    x, y = LABELS[j]
    return (u-x)**2+3*(v-y)**2 == 4


def patches():
    for i, j, k in combinations(range(N), 3):
        if (edge(i, j) and edge(i, k) and edge(j, k) and
                (i, j, k) < (N-1-k, N-1-j, N-1-i)):
            yield i, j, k


def constraints(tri):
    for i in tri:
        a = 2*i
        yield (0, i), {(): ONE, (a, a): -ONE, (a+1, a+1): -ONE}
        for k, x in enumerate(P[i]):
            if x.r < R.l:
                yield (1, i, k), {(): x/R, (a+k,): ONE}
            if (L-x).r < R.l:
                yield (2, i, k), {(): (L-x)/R, (a+k,): -ONE}
    for i, j in combinations(tri, 2):
        poly = {}
        for k in range(2):
            a, b = 2*i+k, 2*j+k
            poly[a,] = P[i][k]-P[j][k]
            poly[b,] = -poly[a,]
            poly[a, a] = poly[b, b] = R/2
            poly[a, b] = -R
        yield (3, i, j), poly


def monomials(tri, order):
    ids = [2*s+k for s in tri for k in range(2)]
    return [m for j in range(order+1)
            for m in combinations_with_replacement(ids, j)]


def gram(row, basis):
    n = len(basis)
    assert len(row) == n*(n+1)//2
    a = [[0]*n for _ in range(n)]
    out = defaultdict(int)
    k = 0
    for j, u in enumerate(basis):
        for i in range(j+1):
            x = a[i][j] = row[k]
            k += 1
            out[tuple(sorted(u+basis[i]))] += x if i == j else 2*x
    pos_def(a)
    return {m: fixed(z, DEN) for m, z in out.items()}


def product(out, a, b, w=ONE):
    for u, c in a.items():
        for v, d in b.items():
            add(out, tuple(sorted(u+v)), c*d*w)


def certificate(rows, out, table=constraints, expected_counts=(632, 1263)):
    patch = list(patches())
    assert len(patch) == 99
    for tri in patch:
        for m, c in gram(next(rows), monomials(tri, 2)).items():
            add(out, m, c)
    seen = set()
    pairs = []
    number = 0
    for tri in patch:
        f = list(table(tri))
        for _, a in f:
            product(out, gram(next(rows), monomials(tri, 1)), a)
            number += 1
        for (k, a), (l, b) in combinations(f, 2):
            key = tuple(sorted((k, l)))
            if key not in seen:
                seen.add(key)
                pairs.append((a, b))
    assert number == expected_counts[0]
    weights = next(rows)
    assert len(pairs) == len(weights) == expected_counts[1] and min(weights) >= 0
    assert next(rows, None) is None
    for (a, b), v in zip(pairs, weights):
        product(out, a, b, fixed(v, DEN))
    print("positive Gram matrices", len(patch)+number, "products", len(pairs))


def project(out):
    # Average over simultaneous central inversion and label reversal.
    sums = {}
    for m, c in out.items():
        f = tuple(sorted(2*(N-1-i//2)+i % 2 for i in m))
        if f < m:
            add(sums, f, -c if len(m) % 2 else c)
        else:
            add(sums, m, c)
    return sums


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    path = Path(__file__).with_name("j120_moments.txt")
    rows = (list(map(int, line.split())) for line in path.read_text().splitlines())
    out = score()
    certificate(rows, out)
    sums = project(out)
    h = sums.pop(())
    error = sum(c.size() for c in sums.values())
    upper = -((-(h.r+error)*10**6)//L.l)
    print("nonconstant orbits", len(sums), "physical error times", T, error)
    print("score upper bound times 10^6", upper)
    assert len(sums) == 11697
    assert h.r*1000 < 39125015*T and error*1000 < 23*T
    assert upper < 4057172000


if __name__ == "__main__":
    main()
