"""Sparse, exact checks for SixGrid §7 and the counts in FiveOrbits.

The sampled grids have no role in proving optimality. On each grid we
partition all three circles at every cut, including reflected endpoints.
The check covers every short and long label and the two linear coefficients
of the first correction (W, eta). No root approximation or jump assumption
is made at any tested finite population.
"""
from fractions import Fraction as F
from math import gcd

if not __debug__:
    raise SystemExit("Run without -O")


def step(x, y):
    return 2*x + 3*y, x + 2*y


def orbit(x, y, total):
    for _ in range(total):
        yield (x + 1)*(y + 1)//2
        x, y = step(x, y)


def distribution():
    s0 = F(17320508075, 10**10)
    s1 = s0 + F(1, 10**10)
    assert s0**2 < 3 < s1**2
    for s in (s0, s1):
        u = [-2+3*s, 1+2*s, 3*s, -1+4*s, 3+4*s, (2+s)*(-2+3*s)]
        assert all(0 < a < b for a, b in zip(u, u[1:]))
        assert ((3+4*s)/(3*s))**2 < F(36508, 10000)
        assert F(38152, 10000) < ((2+s)*(3*s)/(3+4*s))**2 < F(38153, 10000)
        assert (u[2]/u[0])**2 < 3
        z = s/3
        e, a = 2*z - 1, 1 - z - 2*z/3
        assert 0 < a < e/3
        assert s/6-F(10, 100) > e and s/6+F(10, 100) < 1-z
    terms = list(orbit(0, 3, 12))
    assert terms[:4] == [2, 35, 407, 5372]
    assert [(terms[i+4]-terms[i]) % 256 for i in range(4)] == [0, 112, 120, 248]
    assert [((terms[i+8]-2*terms[i+4]+terms[i])//2) % 128
            for i in range(4)] == [16, 80, 48, 112]
    for d in range(7, 17):
        mod = 2**d
        def image(x, y):
            state = x, y
            out = set()
            for _ in range(2*mod):
                out.add((x+1)*(y+1)//2 % mod)
                x, y = step(x, y)
                x, y = x % (2*mod), y % (2*mod)
            assert (x, y) == (state[0] % (2*mod), state[1] % (2*mod))
            return out
        big = image(0, 3) | image(3, 4)
        squares = {x*x % (mod//16) for x in range(mod//16)}
        assert len(big) == mod//2 + len(squares)
        assert {x % 8 for x in big} == {1, 2, 3, 4, 7}
        all_five = big | image(-2, 3) | image(1, 2) | image(-1, 4)
        assert all_five == {x for x in range(mod)
                            if x % 8 != 1 or x % 32 == 1 or x % 128 == 113}
    print("growth, initial differences and dyadic regressions passed")


def check(M, k, q_start):
    assert 3*k*k - M*M == 27 and gcd(M, k) == 3
    N = 2*M*k//3
    Z = 2*(k//3)**2
    T = Z-1
    assert (k//3)**2 % (M//3) == 1
    def reflect(a, b):
        return -a % 3, (-b-1) % N
    def conj(a, b):
        return (b-T*a) % 3, (T*b+(1-T*T)*a) % N
    def point(a, b):
        return (b+(2-Z)*a) % (2*M), (b-Z*a) % (2*k)
    q = q_start
    while True:
        c = Z//2-q
        layer, y = conj(2, c)
        if layer == 0 and 8*N <= 100*y <= 10*N:
            break
        q += 1
        assert q < q_start+5000
    x0 = [(2, c-1), (0, c+T), (1, c+2*T+1)]
    sites = x0 + [reflect(*x) for x in x0[::-1]]
    assert len(set(sites)) == 6
    for i, (a, b) in enumerate(sites):
        assert a == (i+2) % 3 and 0 <= b < N
        x, v = point(a, b)
        assert point(*conj(a, b)) == (x, -v % (2*k))
        assert conj(*conj(a, b)) == (a, b)
    nu = {(0, y): F(1, 2), (1, y+Z): F(1)}
    nu.update({reflect(*p): w for p, w in list(nu.items())})
    assert len(nu) == 4 and not set(sites) & set(nu)
    E = 6*Z-N
    L = N-3*Z
    ell = 2*q+1
    length = [0, 0, E-ell, 0, 0, ell]
    assert E-ell > ell > 1
    for i, (_, b) in enumerate(sites):
        b1 = sites[(i+1) % 6][1]
        assert (Z+b-b1) % N == length[i]
    # Phase values are sampled at integer indices; jumps lie at half indices.
    def label(a, b, offset):
        val = 0
        for i, (u, v) in enumerate(sites):
            if a != u:
                continue
            size = length[i]+offset-Z
            if size > 0 and (v-b) % N < size:
                val += 1
            if size < 0 and (b-v-1) % N < -size:
                val -= 1
        return val

    cuts = [set([0, N]) for _ in range(3)]
    for a, b in set(sites) | set(nu):
        for d in [0, 1]:
            cuts[a].add((b+d) % N)
            for h in (T, Z):
                cuts[(a-1) % 3].add((b-h+d) % N)
    for a, b in nu:
        a1, b1 = conj(a, b)
        cuts[a1].update([b1, b1+1])
    blocks = []
    for a in range(3):
        pts = sorted(cuts[a])
        for b, r in zip(pts, pts[1:]):
            ht = label(a, b, T)
            hz = label(a, b, Z)
            assert ht in (-1, 0, 1) and hz in (0, 1)
            assert hz == ht + int(((a+1) % 3, (b+T) % N) in sites)
            assert (ht == -1) == (conj(a, b) in nu)
            if ht == -1:
                assert r-b == 1
            assert hz == label((-a-1) % 3, (-b-Z) % N, Z)
            assert ht == label((-a-1) % 3, (-b-T) % N, T)
            blocks.append((a, b, r, ht, hz))
    assert sum((r-b)*hz for _, b, r, _, hz in blocks) == E
    assert sum((r-b)*ht for _, b, r, ht, _ in blocks) == E-6

    for W, eta in [(1, 0), (0, 1)]:
        slope = F(W+6*eta, E)
        V = [F(0)]
        for i in range(6):
            V.append(V[-1]+W*(i == 2)+eta-slope*length[i])
        assert V[-1] == 0
        def phi(a, b):
            t, i = min(((b-1-x) % N, i) for i, (v, x) in enumerate(sites) if v == a)
            x = sites[i][1]
            answer = V[i] + slope*(t+F(1, 2))
            for (v, p), m in nu.items():
                if a == v and 0 < (p-x) % N <= t:
                    answer -= m*W
            return answer
        integral = 0
        for a, b, r, _, hz in blocks:
            if hz == 1:
                continue
            val = phi((a+1) % 3, (b+Z) % N)-phi(a, b)
            assert val >= eta
            assert val == phi((a+1) % 3, (r-1+Z) % N)-phi(a, r-1)
            integral += val*(r-b)
        assert integral == W*(L-length[2])+eta*(3*N-E)
    return len(blocks), q, N


if __name__ == "__main__":
    distribution()
    M, k = 0, 3
    tests = pieces = 0
    for j in range(1, 17):
        M, k = step(M, k)
        if j < 5:
            continue
        for a, b in [(1, 4), (1, 1), (13, 7), (42, 1)]:
            if j < 8 and a == 42:
                continue
            count, q, N = check(M, k, a*k//b)
            tests += 1
            pieces += count
    print(tests, "placements,", pieces, "constant pieces, last period", N)
