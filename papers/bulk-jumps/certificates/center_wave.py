"""Exact endpoint envelopes, two-scale estimates and all triangular seams.

Only integers are used. Independent endpoint tests allow any values
satisfying the four compatibility inequalities, even without a known
mesh between the ports. Full-mesh tests check all of the original
three inequalities again after replacement.
"""
from collections import Counter
from random import Random

rng = Random(20270103)
stats = Counter()


def clip(v, a, b):
    assert a <= b
    return max(a, min(b, v))


def profile(L, X, p, lo, hi, q):
    S, T = max(lo.values()), min(hi.values())
    low = [(r, y) for x in X for r, y in ((-x, p[x]), (x, lo[x]))]
    high = [(r, y) for x in X for r, y in ((L-x, hi[x]), (L+x, q[x]))]
    a = max(min(p[x], q[x]) for x in X)
    b = min(max(p[x], q[x]) for x in X)
    C = clip(rng.randint(a, b), min(S, T), max(S, T))
    f = {}
    M = X[-1]
    for k in range(-M, L+M+1, 2):
        lower = max((y for r, y in low if r >= k), default=C-10**6)
        upper = min((y for r, y in high if r <= k), default=C+10**6)
        f[k] = clip(C, lower, upper)
        if k > -M:
            assert f[k-2] >= f[k]
    for x in X:
        assert f[-x] >= p[x] and f[x] >= lo[x]
        assert f[L-x] <= hi[x] and f[L+x] <= q[x]
        if L <= x <= M-L:
            if p[x-L] >= q[x-L]:
                assert f[-x] == p[x] and f[L+x] == q[x]
                stats["propagated pairs"] += 1
            if p[x+L] <= q[x+L]:
                assert f[-x] == f[L+x] == C
                stats["constant pairs"] += 1
    stats["reversed inner ports"] += S > T
    stats["port sets"] += 1
    return f


def ports(L, M):
    # Build direct lower and upper bounds. No assumptions on monotonicity
    # of lo,hi other than the compatibility needed by (6).
    X = list(range(0, M+1, 2))
    p = dict(zip(X, sorted(rng.choices(range(-9, 10), k=len(X)))))
    q = dict(zip(X, sorted(rng.choices(range(-9, 10), k=len(X)), reverse=True)))
    lo, hi = {}, {}
    for x in X:
        cap = p[x] if x < L else min(p[x], q[x-L])
        lo[x] = cap-rng.randrange(6)
    for y in X:
        floor = max([q[y]] + [lo[x] for x in X if x+y >= L]
                    + ([p[y-L]] if y >= L else []))
        hi[y] = floor+rng.randrange(6)
    profile(L, X, p, lo, hi, q)


def check(A, c, controls):
    for (x, t), (p, q) in A.items():
        assert p >= q and (x or p == q)
        if (x+2, t) in A:
            pp, qq = A[x+2, t]
            assert pp-qq >= p-q
        if (x+1, t+1) in A:
            pp, qq = A[x+1, t+1]
            assert pp >= p
            if controls and t > c:
                assert qq <= q
        if (x-1, t+1) in A:
            pp, qq = A[x-1, t+1]
            assert qq >= q
            if controls and t+1 <= c:
                assert pp <= p


def whole(L, case):
    R = 12*L
    M = R+12*L
    X = list(range(0, M+1, 2))
    c = rng.randrange(1, L)
    # A superposition of a wall wave, a strictly increasing horizontal
    # displacement, shear, and a transverse jump at the inner dividing row.
    value = rng.randint(0, 3)
    field = {}
    for i in range(-M, L+M+1, 2):
        value -= rng.choice((0, 0, 0, 0, 1, 2, 4))
        field[i] = value
    jump = rng.choice((0, R//2, R, 5*R, 12*R))
    alpha = rng.randrange(3)
    slope = rng.randrange(-alpha, alpha+1)
    mesh = {}
    for t in range(L+1):
        for x in range(t % 2, M+1, 2):
            phase = slope*t + jump*(t > c)
            mesh[x, t] = (field[t-x]+alpha*x+phase,
                          field[t+x]-alpha*x+phase)
    check(mesh, c, True)
    p = {x: mesh[x, 0][0] for x in X}
    lo = {x: mesh[x, 0][1] for x in X}
    hi = {x: mesh[x, L][0] for x in X}
    q = {x: mesh[x, L][1] for x in X}
    if p[R] <= q[R]:
        cutoff = R-2*L
        z = rng.randint(p[R], q[R])
        f = {k: z for k in range(-M, L+M+1, 2)}
        stats["flat meshes"] += 1
    else:
        cutoff = R+5*L
        f = profile(L, X, p, lo, hi, q)
        stats["wave meshes"] += 1
    new = mesh.copy()
    for x, t in mesh:
        if 0 < t < L and x <= cutoff-abs(t-c):
            new[x, t] = f[t-x], f[t+x]
            z = max(L, x+(x % 2))
            assert f[t-x]-f[t+x] <= max(0, p[z+2*L]-q[z+2*L])
            stats["replaced cells"] += 1
    check(new, c, False)


if __name__ == "__main__":
    for L in (4, 6, 8, 12):
        for _ in range(180):
            ports(L, 5*L)
        for case in range(36):
            whole(L, case)
    assert min(stats.values()) > 0
    print(dict(stats))
