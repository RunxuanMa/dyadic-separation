"""Exact finite checks for AvoidLevels and LogTangent. No optimizer search."""
from fractions import Fraction as F


def table():
    # Build all 54 rows explicitly, indexing the 95 columns from zero.
    d, h = F(47, 100), F(5451, 10000)
    rows = [[1]*(j+1) + [0]*(93-2*j) + [h]*(j+1) for j in range(47)]
    for j in range(7):
        p = [int(min(abs(i-t) for t in (0, 14, 28)) <= j) for i in range(29)]
        for i in range(1, 20):
            if not j:
                z = 0 if i < 14 else d*int(i % 2 == 0)
            else:
                z = 1 if i <= j or 14-j <= i <= 12+j else d if i > 12+j else 0
            p.append(z)
        rows.append([1]*47 + [h+(1-h)*v for v in p])
    assert len(rows) == 54 and all(len(r) == 95 and r[0] == 1 for r in rows)
    for r, t in zip(rows, rows[1:]):
        for i, b in enumerate(t):
            assert 1 >= b >= max(r[max(i-1, 0):i+2]) >= 0
    es = set(sum((x-y)**2 for x, y in zip(r, r[1:])) for r in rows)
    assert es == {1+h*h, (1-h)**2*(5+6*d*d), (1-h)**2*(6+(1-d)**2)}
    assert min(es) > F(1297, 1000)
    assert F(1, 12) < (F(27, 94)+F(1442, 10**6))**2
    assert F(33173, 25600) < F(129584, 100000) < F(129597, 100000) < min(es)


def chain(m, k):
    # Two nonflat links in a long wall-to-wall row.
    # k is only a rational tangent denominator, not a grid height.
    s = F(1, k)
    a, b = (1-s*s)/(1+s*s), 2*s/(1+s*s)
    g = F(1, m)
    E = 4*(1-a)/g**2
    assert a*a+b*b == 1 and 1 < E < 2
    sig = E*g*g/2
    ell = m-sig
    q = m//2
    X = [(i, 1) if i < q else (i-sig, 1) if i > q else (i-1+a, 1+b)
         for i in range(m+1)]
    U = [(x-i, y-1) for i, (x, y) in enumerate(X)]
    da = -g*g/4
    db = -a*da/b
    V = [(0, 0) if i < q else (2*da, 0) if i > q else (da, db)
         for i in range(m+1)]
    assert X[0][0] == 0 and X[-1][0] == ell and V[-1][0] == -g*g/2
    # Positive horizontal flow one, true normal directions, imposed body
    # on the arch and its two neighbors. No distance-sum optimum asserted.
    body = [[F(0), F(0)] for _ in X]
    for i in range(m):
        d = [X[i+1][j]-X[i][j] for j in range(2)]
        assert sum(x*x for x in d) == 1
        assert sum(d[j]*(V[i+1][j]-V[i][j]) for j in range(2)) == 0
        for j in range(2):
            body[i][j] += F(d[j], d[0])
            body[i+1][j] -= F(d[j], d[0])
    body[0][0] -= 1
    body[-1][0] += 1
    assert sum(v*f for v2, f2 in zip(V, body) for v, f in zip(v2, f2)) == -g*g/2
    assert all(abs(v) <= abs(u) for w, t in zip(V, U) for v, u in zip(w, t))
    assert len(set(U)) == 3


if __name__ == "__main__":
    table()
    for i in (3, 8, 39, 100, 711):
        chain(2*i, 5*i)
    print("OK: 54 rows, 95 columns; 5 three-translation equilibrium tests")
