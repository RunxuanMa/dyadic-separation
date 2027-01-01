"""Independent finite checks for OrderedRelay. Requires only Python 3.

Use intersections of circles, then verify using the actual Euclidean edges.
A floating point check (Decimal), not part of the analytic proof.
"""
from decimal import Decimal as D, getcontext

getcontext().prec = 65
s = D(3).sqrt()
alpha = s / 2
half = D(".5")
zero = D(0), D(0)
B0 = -half, alpha
tol = D("1e-46")


def plus(p, q):
    return p[0]+q[0], p[1]+q[1]


def scale(k, p):
    return k*p[0], k*p[1]


def sub(p, q):
    return plus(p, scale(-1, q))


def sq(p):
    return p[0]**2 + p[1]**2


def perp(p):
    return -p[1], p[0]


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def solve(p, q, z):
    return det(z, q)/det(p, q), det(p, z)/det(p, q)


def unit(x):
    return x, (1-x**2).sqrt()


def circle(old, core, sign):
    d = sub(core, old)
    a = (sq(d)+3)/(2*sq(d))
    b = sign*(4/sq(d)-a*a).sqrt()
    return plus(old, plus(scale(a, d), scale(b, perp(d))))


def check(n, G=D("0.5"), b=D(1)):
    # 2n=mL.  Use a finite number of exterior translates to test the
    # translation rule, which is identical at all greater heights.
    L = 1/(200*G*b)
    m = 2*n/L
    g = G/m
    eps, d, theta = b/10, b/50, D(".8")
    rho = (4-3*theta)*G*b
    k = 2*G*b*b-rho*(b+2*d)
    C = -eps/s+d
    S = (3*b-4*C+k*L/(2*s))/d
    W, N = D(1), g ** D(".95")
    h = g*b
    c = (1-h*h).sqrt()
    E1, B1 = (c, -h), (-c/2+alpha*h, alpha*c+h/2)
    Ad = unit(half-s*d*g)
    lam, mu = solve(E1, B1, (c, h))
    a = theta*mu
    X = {}
    for q in range(-8, 2*n+10):
        for j in range(4):
            X[q, j] = plus((q*c, (q % 2)*h), scale(j, B1))
    for side, parity, core, seam in [(-1, 0, 0, -1), (1, 1, 3, 4)]:
        X[parity, seam] = plus(X[parity, core], scale(side, unit(-half+eps*g)))
        for step, indices in [(1, range(1, n+4)), (-1, range(-1, -4, -1))]:
            for i in indices:
                q = 2*i+parity
                old = X[q-2*step, seam]
                new = circle(old, X[q, core], step*side)
                X[q, seam] = new
                X[q-step, seam] = scale(half, plus(old, new))
    for q in range(-4, 2*n+4):
        X[q, -2] = sub(X[q+1, -1], Ad)
        for j in range(-3, -7, -1):
            X[q, j] = sub(X[q, j+1], B0)
        for j in range(5, 9):
            X[q, j] = plus(X[q, j-1], B0)

    def edge(q, j, dq=1, dj=0):
        return sub(X[q+dq, j+dj], X[q, j])

    # Non-neighbours are controlled by the maximum displacement.
    max_dev = max(sq(sub(p, (q-half*j, j*alpha))) for (q, j), p in X.items())
    assert 4*max_dev < (s-1)**2
    for q, j in X:
        for dq, dj in [(1, 0), (0, 1), (1, 1)]:
            if (q+dq, j+dj) in X:
                assert sq(edge(q, j, dq, dj)) >= 1-tol

    net = {key: zero for key in X}
    forces = {}

    def load(q, j, dq, dj, value):
        u, v = (q, j), (q+dq, j+dj)
        assert value > 0 and (u, v) not in forces
        forces[u, v] = value
        e = sub(X[v], X[u])
        assert abs(sq(e)-1) < tol
        net[u] = plus(net[u], scale(value, e))
        net[v] = sub(net[v], scale(value, e))

    def horizontal(q, j, value):
        load(q, j, 1, 0, value)

    def slope(q, j, value):
        load(q, j, 0, 1, value)

    P = [D(1)]*4
    T = mu*sum(P)-3*a
    last_R = D(0)
    for j, start, value in [(-1, -2, S), (-2, -3, W), (4, -1, N)]:
        for q in [start, start+1]:
            horizontal(q, j, value)
    for i in range(n):
        q = 2*i
        bot, top = edge(q, -1, 0, 1), edge(q+1, 3, 0, 1)
        xi, eta = solve(E1, B1, bot)
        xp, etp = solve(E1, B1, top)
        R, Rp = xi/eta, xp/etp
        if i:
            P[3] += (a-last_R*T)/lam
            T *= (1-mu*last_R/lam)/(1-mu*R/lam)
            P[0] += (R*T-a)/lam
        last_R = Rp
        assert abs(T-(mu*sum(P)-3*a)) < tol
        for j in range(4):
            horizontal(q, j, P[j])
            horizontal(q+1, j, lam*P[j]-(a if j < 3 else Rp*T))
            if j < 3:
                load(q+1, j, 1, 1, a)
                slope(q, j, T-mu*sum(P[:j+1])+j*a)
                slope(q+1, j, mu*sum(P[:j+1])-(j+1)*a)
        slope(q, -1, T/eta)
        slope(q+1, 3, T/etp)
        H, Ht = edge(q, -1), edge(q+1, 4)
        S, t = solve(H, scale(-1, Ad), sub(scale(S, edge(q-1, -1)), scale(T/eta, bot)))
        W, r = solve(H, scale(-1, B0), sub(scale(W, edge(q-2, -2)), scale(t, Ad)))
        N, rt = solve(Ht, B0, plus(scale(N, edge(q, 4)), scale(T/etp, top)))
        for row, start, val in [(-1, q, S), (-2, q-1, W), (4, q+1, N)]:
            for dx in range(2):
                horizontal(start+dx, row, val)
        load(q-1, -2, 1, 1, t)
        for j in range(-6, -2):
            slope(q-1, j, r)
        for j in range(4, 8):
            slope(q+1, j, rt)
        # Check a finite single-site move into each seam.
        for r0, j, sign, direction in [(q+1, -1, 1, H), (q+2, 4, -1, Ht)]:
            trial = plus(X[r0, j], scale(sign*h/100, perp(direction)))
            for dx, dy in [(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]:
                assert sq(sub(trial, X[r0+dx, j+dy])) > 1
    err = max(sq(net[q, j]) for q in range(2, 2*n-2) for j in range(-5, 8)).sqrt()
    assert err < tol
    # Form the signed cumulative curves on two physical cuts, from actual
    # coordinates and loads, using the limiting reference mark C.
    errors = []
    for cut in [n//2, 3*n//2]:
        total = high = D(0)
        for j in range(-2, 5):
            q = cut+j//2
            value = forces[(q, j), (q+1, j)]
            u = (X[q, j][0]-(q-half*j))/(s*g)
            total += s*(u-C)*value
            high = max(total, high)
        target = k*(cut/m-L/2)
        if n >= 48:
            assert target*total > 0
            assert abs(total-target) < abs(target)
        errors.extend([abs(high-max(target, 0)), abs(target-total)])
    print(f"pairs={n}  forces={len(forces)}  balance={err:.2E}  mark_error={max(errors):.3E}")
    return max(errors)


if __name__ == "__main__":
    values = [check(n) for n in (12, 48, 192, 768)]
    assert all(y < D(".6")*x for x, y in zip(values, values[1:]))
    check(384, D("17.25"), D(".1"))
