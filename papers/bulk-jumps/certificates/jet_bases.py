"""Exact independent checks of the compressed finite convex enumeration.

Run with Python 3 and SymPy. The square example uses the actual gradient
of twelve sites, all sixteen choices of moving sites and all 24 by 24
active Jacobians. No floating point optimizer is used.
"""
from itertools import product

from sympy import Matrix, Rational, zeros, sqrt, expand, radsimp


def twelve():
    side = 3
    X = []
    for p, d in [((0, 0), (1, 0)), ((3, 0), (0, 1)),
                 ((3, 3), (-1, 0)), ((0, 3), (0, -1))]:
        for i in range(side):
            X.append((Matrix(p)+i*Matrix(d))/side)
    n = len(X)
    e = [(i, (i+1) % n) for i in range(n)]
    walls = [(i, a, 1-2*X[i][a]) for i in range(n) for a in range(2)
             if X[i][a] in (0, 1)]
    assert n == 12 and len(walls) == 16
    assert {(i, j) for i in range(n) for j in range(i+1, n)
            if (X[i]-X[j]).dot(X[i]-X[j]) <= Rational(1, 9)} == {
                tuple(sorted(row)) for row in e}
    g = []
    for i in range(n):
        v = zeros(2, 1)
        for j in range(n):
            if i != j:
                w = X[i]-X[j]
                v += w/sqrt(w.dot(w))
        g.append(v)
    c = 1+sqrt(2)+6/sqrt(10)+3/sqrt(13)+3/sqrt(5)
    price = zeros(2*n, 1)
    for i, axis, sign in walls:
        if i % 3:
            assert expand(radsimp(g[i][axis]*sign+c)) == 0
            price[2*i+axis] = sign
    assert price.dot(price) == 8
    # Terminal contact rows and corner walls form a set of four
    # positive dependencies. Its kernel is exactly the eight inward axes.
    A = zeros(n, 2*n)
    for row, (i, j) in enumerate(e):
        v = side*(X[j]-X[i])
        for a in range(2):
            A[row, 2*i+a] = -v[a]
            A[row, 2*j+a] = v[a]
    B = zeros(len(walls), 2*n)
    for row, (i, a, sign) in enumerate(walls):
        B[row, 2*i+a] = sign
    corner = [r for r, (i, _, _) in enumerate(walls) if i % 3 == 0]
    F = A.col_join(B[corner, :])
    assert F.rank() == 16 and F*price == zeros(20, 1)
    assert F.T*Matrix([1]*20) == zeros(2*n, 1)
    assert A.col_join(B).rank() == 24
    z = Rational(1, 16)
    winners = set()
    linear = {}
    for bits in product(range(2), repeat=4):
        moving = {3*i+1+bits[i] for i in range(4)}
        v0 = zeros(2*n, 1)
        v1 = zeros(2*n, 1)
        for i in moving:
            for a in range(2):
                v0[2*i+a] = price[2*i+a]/4
        assert price.dot(v0) == 1 and F*v0 == zeros(20, 1)
        Q = zeros(n, 1)
        J = A.copy()
        for row, (i, j) in enumerate(e):
            t = side*(X[j]-X[i])
            u = v0[2*j:2*j+2, :]-v0[2*i:2*i+2, :]
            Q[row] = side*u.dot(u)/2
            for a in range(2):
                J[row, 2*j+a] += side*u[a]
                J[row, 2*i+a] -= side*u[a]
            w = v1[2*i:2*i+2, :]+(z-Q[row])*t
            if j % 3:
                v1[2*j:2*j+2, :] = w
            else:
                assert w == zeros(2, 1)
        assert A*v1+Q == Matrix([z]*n)
        assert min(B*v0) == 0 and B[corner, :]*v1 == zeros(8, 1)
        keep = tuple(r for r, (i, _, _) in enumerate(walls) if i not in moving)
        assert all((B*v0)[r] == (0 if r in keep else Rational(1, 4))
                   for r in range(16))
        square = J.col_join(B[list(keep), :])
        assert square.shape == (24, 24)
        assert square.det() != 0
        # Positive multipliers verify optimality on the entire convex
        # reverse problem. No root or tangent direction is presumed.
        weights = square.T.inv()*price
        assert min(weights) > 0
        assert all(x == Rational(2, 3) for x in weights[:12])
        assert sum(weights[:12])*2*z == 1
        assert set(v0).issubset({-Rational(1, 4), 0, Rational(1, 4)})
        winners.add(keep)
        # Restore the usual parameter t=1/3+r^2, replacing the
        # normalization z=1/16 by z=1. All constant terms in the LP
        # for the next coefficient vanish on the selected basis.
        x, y = 4*v0, 16*v1
        assert B*y == zeros(len(walls), 1)
        stacked = lambda w, i: w[2*i:2*i+2, :]
        for i, j in e:
            delta = stacked(x, j)-stacked(x, i)
            tilt = stacked(y, j)-stacked(y, i)
            assert delta.dot(tilt) == 0
        # Score gain, the negative of the second loss coefficient.
        gain = sum(g[i].dot(stacked(y, i)) for i in range(n))
        for i in range(n):
            for j in range(i+1, n):
                a = X[i]-X[j]
                b = stacked(x, i)-stacked(x, j)
                gain += (a.dot(a)*b.dot(b)-a.dot(b)**2)/(2*a.dot(a)**Rational(3, 2))
        linear[bits] = expand(radsimp(gain))
    assert len(winners) == 16
    assert c/sqrt(z) == 4*c
    base = linear[(0, 0, 0, 0)]
    expected = (13 + 9*sqrt(2)/4 - 4*sqrt(5)/25
                + 9*sqrt(10)/50 - 28*sqrt(13)/169)
    assert expand(base-expected) == 0
    for bits, gain in linear.items():
        m = sum(bits[i] != bits[(i+1) % 4] for i in range(4))
        q = sum(bits[i] != bits[i+2] for i in range(2))
        predicted = m*(9/(8*sqrt(2))-6/(5*sqrt(5)))+q*3/(10*sqrt(10))
        assert expand(radsimp(base-gain-predicted)) == 0
    assert [b for b, gain in linear.items() if gain == base] == [(0,)*4, (1,)*4]
    # In each oriented basis x_i^2=z and sum x_i=1. All complex
    # solutions are real here. Simultaneous sign reversal is redundant.
    values = set()
    for b in product((-1, 1), repeat=4):
        if sum(b):
            values.add(tuple(Rational(a, sum(b)) for a in b))
    assert len(values) == 5 <= 2**(8-4-1)
    assert sum(1 for v in values if min(v) >= 0) == 1
    return len(winners)


def high_family(d):
    # Work in the u-basis of the polytope in paper II.
    H = Matrix(d, d, lambda i, j: 1 if i == j else
               (-Rational(1, 2) if abs(i-j) == 2 else 0))
    X = [Matrix([int(j < i) for j in range(d)]) for i in range(d+1)]
    W = X[-1].copy()
    W[d-2] -= Rational(1, 4*d)
    for i in range(1, d+1):
        values = [(H*(q-X[i-1]))[i-1] for q in X+[W]]
        assert min(values) == 0 and max(values) == 1
        assert [r for r, v in enumerate(values) if v == 1] == [i, i+1]
        assert [r for r, v in enumerate(values) if v == 0] == (
            [i-2, i-1] if i >= 2 else [0])
    G = 0
    for x in X[:-1]:
        delta = X[-1]-x
        G += (H*delta)[d-2]/sqrt(delta.dot(H*delta))
    assert G == (1/sqrt(2) if d == 2 else (d+1)/(2*sqrt(2)))
    D = d*(d+1)
    dims = [1]+[d]*(d-1)+[2*d-1]
    rows = [0]+[d]*(d-1)+[2*d]
    assert sum(dims) == sum(rows) == D
    left, picked = 0, 0
    for j in range(d):
        assert left <= picked+rows[j]
        left += dims[j]
        picked += rows[j]
        assert left-picked == 1
    assert sum(j*(rows[j]-dims[j]) for j in range(d+1)) == d
    # x_d = 1/G. Unit score normalization. Squaring it once
    # keeps the following recurrence in the rationals.
    Z = (1/G)**2/2
    for j in range(1, d):
        Z = Z*Z/2
    assert Z == 1/(2**(2**d-1) * G**(2**d))


if __name__ == "__main__":
    count = twelve()
    for k in range(2, 12):
        high_family(k)
    print(f"{count} exact twelve-site bases and second terms, 10 polytope depths passed")
