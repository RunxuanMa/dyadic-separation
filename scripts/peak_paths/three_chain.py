"""Exact regression for ThreeChain and the two terminal populations.

The analytical proof uses fixed R chosen by irrational rotation and then a
sufficiently large grid. The samples here independently reconstruct the
reference windows by summing the primitive, including at every endpoint.
They check the signs needed in the proof, without estimating a cutoff.
"""
from fractions import Fraction as F
from math import gcd, lcm

if not __debug__:
    raise SystemExit("Run without -O")


def counts():
    lo = F(173205080756, 10**11)
    hi = lo + F(1, 10**11)
    assert lo**2 < 3 < hi**2
    seeds = [(-2, 3), (-5, 5), (1, 2), (0, 3), (-1, 4), (1, 3),
             (1, 4), (2, 4), (3, 4), (5, 4)]
    upper = [x+y*hi for x, y in seeds]
    lower = [x+y*lo for x, y in seeds]
    assert all(0 < a < b for a, b in zip(upper, lower[1:]))
    for i in range(9):
        bound = F(163722, 100000) if i == 5 else F(15, 10)
        assert (upper[i+1]/lower[i])**2 < bound
    assert (lower[6]/upper[5])**2 > F(163721, 100000)
    for g, D, h, a, target in [(1, 26, 3, 17, 434), (2, 44, 2, 5, 1058)]:
        d = D//(g*g)
        z0, z1 = (a+lo)/d, (a+hi)/d
        L0, L1 = 1-z1, 1-z0
        e0, e1 = h*z0-h+1, h*z1-h+1
        assert 0 < e0 < e1 < L0 < L1 < 2*e0
        assert g*d*L0 > 4*hi and g*d*(L1-e0) < 4*lo
        assert 2*D*lo*g*F(996, 1000)/(128*e1) > F(target, 100)


def tails(R):
    u = {-R-1: F(0), -R-2: F(0), 0: F(4, 5), -1: F(1, 5)}
    for j in range(-1, -R, -1):
        u[j-1] = u[j]**2/16
    a = {j: (u[j], 2*u[j-1], 4*u[j-2]) for j in range(-R, 0)}
    a[0] = (F(4, 5), F(1, 2), F(1, 5))
    a[-R-1] = (F(0),)*3
    for j in range(1, R+2):
        a[j] = tuple(1-x for x in reversed(a[-j]))
    unit = lcm(*(x.denominator for row in a.values() for x in row))
    return unit, {j: tuple(int(x*unit) for x in row) for j, row in a.items()}


def check(M, k, R):
    g = gcd(M, k)
    D = 3*k*k-M*M
    assert (D, g) in [(26, 1), (44, 2)]
    h = 4-g
    p = h-1
    N = 2*M*k//g
    T = 2*(k//g)*pow(k//g, -1, M//g)-1
    one, rows = tails(R)

    def loc(i, j):
        return i % g, (i*T+j) % N

    def conj(a, b):
        return (b-T*a) % g, (T*b+(1-T*T)*a) % N

    x = [[0]*N for _ in range(g)]
    for j in range(-R-1, R+1):
        for r, i in enumerate((-1, 0, 1)):
            a, b = loc(i, j)
            assert not x[a][b]
            x[a][b] = rows[j+1][r]-rows[j][r]
            assert x[a][b] >= 0
    if g == 2:
        for j in (-1, 0):
            x[0][N//2+j] = one//2
    f = [[0]*N for _ in range(g)]
    for a in range(g):
        # Every layer in these two examples is reflection-invariant.
        assert sum(x[a]) == h*one
        for b in range(N-1):
            f[a][b+1] = f[a][b]+N*x[a][b]-h*one
        assert sum(f[a]) == 0

    H = {}
    Y = {}
    for a in range(g):
        for b in range(N):
            addr = (a, b)
            c, e = (a+1) % g, (b+T) % N
            raw = f[c][e]-f[a][b]+one*(h*T-p*N//g)
            assert raw % N == 0
            H[addr] = raw//N
            Y[addr] = H[addr]+x[c][e]
            assert Y[addr] >= 0
            assert x[a][b] == x[-a % g][-1-b]

    covered = set()
    psi = {}
    for j in range(-R, R+1):
        U, V, W = rows[j]
        ideals = [U, V-U, W-V, one-W]
        for i, t in zip(range(-2, 2), ideals):
            assert H[loc(i, j)] == t
            assert conj(*loc(i, j)) == loc(j, i)
            assert loc(i, j) not in covered
            covered.add(loc(i, j))
        penalty = [v*(one-v) for v in ideals]
        pos = sum(max(c, 0) for c in penalty)
        neg = -sum(min(c, 0) for c in penalty)
        assert 0 < pos < neg
        assert penalty[1 if j <= 0 else 2] < 0
        w = F(0)
        for i, c in zip(range(-2, 2), penalty):
            val = F(c*(pos+neg), 2*(pos if c >= 0 else neg))
            assert val > c or val == c == 0
            w += val
            if w:
                assert loc(j, i+1) not in psi
                psi[loc(j, i+1)] = w
        assert w == 0

    for addr, val in H.items():
        if val not in (0, one) and addr not in covered:
            a, b = conj(*addr)
            assert 2*val == one and x[a][b] > 0
    for (a, b), val in psi.items():
        assert psi[-a % g, -b % N] == -val
        start = (a, b) if val > 0 else ((a-1) % g, (b-T-1) % N)
        assert Y[conj(*start)] > 0
    return N*g


if __name__ == "__main__":
    counts()
    grids = [(43, 25), (161, 93), (62, 36), (232, 134)]
    total = sum(check(M, k, R) for M, k in grids for R in [3, 6, 9])
    print("Ratios, slopes, jumps and all", total, "reference starts passed.")
