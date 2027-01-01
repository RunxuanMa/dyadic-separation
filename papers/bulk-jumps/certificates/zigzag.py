"""Numerical regression for ZigzagRise and ZigzagSwap. No stress solver.

Positions are recorded as offsets to avoid loss of significance. All horizontal
forces except at a tilted step are recovered using row equilibrium, without
the formulas for the individual plateaus in the proof.
"""
from math import sqrt
import numpy as np


def test(m, G, E, N, L, B):
    g = G / m
    d = E * g * g / 4
    alpha = sqrt(3) / 2
    height = sqrt(1.34 * E / (2 * N)) * g
    assert m % 2 == 0 and N % 2 == 1 and N >= 3
    b = m // 4 - N * np.arange(L + 2)
    r = b[1:] - 1
    assert r[-1] > 2
    p = [0.]
    u, beta, R = [], [], []
    T = 0.5
    for j in range(L):
        z = 0
        for _ in range(12):
            w = height - p[j] - z
            U = d - w*w / (1 + sqrt(1-w*w))
            z = (U-U*U) / (sqrt(1-(0.5-U)**2) + alpha)
        u.append(U)
        beta.append(z)
        assert 0.5*d < U < d and 2*z > 0.5*d
        p.append(p[-1] + 2*z)
        ct = (0.5-U) / (alpha+z) * w / sqrt(1-w*w)
        R.append(2*ct*T / (1+ct))
        T -= R[-1]
    assert T > 0.4 and (height-p[-1]-2*d)**2 > 2*d/N

    def row(t, a, y):
        n = m + 1 - (t % 2)
        result = np.empty((n, 2))
        result[:len(a), 0] = a
        result[:len(y), 1] = y
        result[-len(a):] = result[:len(a)][::-1].copy() * [-1, 1] - [2*d, 0]
        return result

    def original(t):
        j, short = divmod(t, 2)
        x = np.arange(m//2 + 1-short)
        if short:
            a = np.where(x <= r[j], -u[j], -d)
            y = np.where(x <= r[j], p[j]+beta[j], height)
        else:
            l = np.clip(x-(b[j]-N), 0, N)
            a = -l*(d/N)
            y = np.where(l == N, height, np.where(l % 2, height-2*d, p[j]))
        return row(t, a, y)

    j0 = 1 + (L-1) % B

    def changed(t):
        if t < 2*j0 or t == 2*L:
            return original(t)
        q, h = divmod(t-2*j0, 2*B)
        j = j0 + B*q
        x = np.arange(m//2+1-(t%2)) + (t%2)/2
        base = p[j0]+(2+4*q)*d
        if h == 2*B-1:
            return row(t, np.full_like(x, -d),
                       np.where(x >= b[j+B]+0.5, height, base+2*d))
        high = (x >= b[j]-h/2)
        y = np.where(high, height, base)
        for l in range(1, (N+1)//2):
            island = abs(x-b[j]+2*l*B) <= h/2
            assert not np.any(island & high)
            high |= island
            y[island] = height-2*d
        changes = np.cumsum(np.r_[False, high[1:] != high[:-1]])
        assert changes[-1] == N
        return row(t, -changes*(d/N), y)

    def check(t, X, below):
        assert np.max(abs(X)) < 0.01
        assert X[0, 0] + (t % 2)/2 >= -1e-14
        assert X[-1, 0] - (t % 2)/2 <= -2*d+1e-14
        # All non-neighbours have separation >= sqrt(3)-.03.
        pairs = [np.diff(X, axis=0)+[1., 0.]]
        if t % 2:
            pairs.extend([X-below[:-1]+[.5, alpha], X-below[1:]+[-.5, alpha]])
        elif t > 0:
            pairs.extend([X[:-1]-below+[-.5, alpha], X[1:]-below+[.5, alpha]])
        for steps in pairs:
            assert np.min(np.sum(steps**2, axis=1)) >= 1-1e-14

    old = [original(t) for t in range(2*L+1)]
    prev = None
    saving = 0.
    for t, X in enumerate(old):
        Y = changed(t)
        check(t, X, old[t-1])
        check(t, Y, prev)
        saving += np.sum(X[:, 1]-Y[:, 1]) / m
        prev = Y
    assert saving > 0

    f = [np.zeros_like(X) for X in old]
    work = [0., 0.]
    A = 0.

    def point(t, i, side):
        return (t, i if side == 1 else len(old[t])-1-i)

    def step(P, Q, mass):
        t, i = P
        v, k = Q
        z = old[v][k] - old[t][i]
        e = z + [k - i + ((v%2)-(t%2))/2, (v-t)*alpha]
        assert abs(e@e-1.) < 2e-14 and e[1] > 0
        force = e * (mass/e[1])
        f[t][i] -= force
        f[v][k] += force
        work[int(t == v)] += mass*z[1]/g

    for side in (1, -1):
        for j, mass in enumerate(R+[T]):
            i = r[j] if j < L else 1
            P = point(0, i, side)
            f[0][P[1], 1] += mass
            for h in range(L):
                Q = point(2*h+1, i - (h > j), side)
                step(P, Q, mass)
                if h == j:
                    P = Q
                    Q = point(2*h+1, i+1, side)
                    step(P, Q, mass)
                    i += 2
                P = point(2*h+2, i, side)
                step(Q, P, mass)
            f[2*L][P[1], 1] -= mass
            A += mass * old[2*L][P[1], 1]/g

    wall = 0.
    for t, (X, F) in enumerate(zip(old, f)):
        cumulative = np.cumsum(F[:, 0])
        load = 0. if t%2 else -cumulative[b[t//2]-N]
        assert load >= -1e-12
        wall += load
        q = cumulative[:-1]+load
        assert min(q) > -2e-12
        horizontal = np.diff(X, axis=0)
        assert np.max(abs(horizontal[q > 2e-12]), initial=0.) < 1.e-14
        F[0, 0] += load
        F[-1, 0] -= load
        F[1:, 0] += q
        F[:-1, 0] -= q
        assert np.max(abs(F)) < 3e-12
    assert abs(A-sum(work)) < 1.e-12
    assert abs(2*A-E*g*wall-work[1]) < g*g
    print(f"{m=} {N=} {L=} {B=} ratio={E*g*wall/A:.6f} "
          f"slant={work[0]:.7f} mean-vertical saving={saving:.8g}")


if __name__ == '__main__':
    # Moderate finite sizes. Directly check the actual inequalities in the
    # construction instead of the deliberately conservative lambda conditions.
    test(1536, .32, 1.292, 3, 107, 100)
    test(3072, .50, 1.32006, 7, 102, 100)
    test(2496, .5, 1.296, 11, 52, 12)
    test(2400, .25, 1.29, 19, 25, 10)
    test(6000, 1., 1.29, 3, 341, 12)
