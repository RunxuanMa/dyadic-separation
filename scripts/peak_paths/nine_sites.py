"""Exact regression of NineBuild and the population arithmetic in SevenOrbits.

These sample grids check all the cut intervals of the two placements.
They are not certificates of a finite packing optimum. The independent
universal inequality for arbitrary competitors uses nine_loads.cpp.
"""
from fractions import Fraction as F
from math import gcd

from six_sites import orbit, step

if not __debug__:
    raise SystemExit("Run without -O")


def distribution():
    low = F(17320508075, 10**10)
    high = low + F(1, 10**10)
    assert low**2 < 3 < high**2
    for s in (low, high):
        u = [-2+3*s, 5*(s-1), 1+2*s, 3*s, -1+4*s, 1+4*s,
             3+4*s, (2+s)*(-2+3*s)]
        assert all(0 < a < b for a, b in zip(u, u[1:]))
        assert max((b/a)**2 for a, b in zip(u, u[1:])) == (u[5]/u[4])**2
        assert F(178855, 10**5) < (u[5]/u[4])**2 < F(178856, 10**5)
        v = [u[i] for i in (1, 3, 5, 6)] + [u[1]*(2+s)]
        assert max((b/a)**2 for a, b in zip(v, v[1:])) == (u[5]/u[3])**2
        assert F(232801, 10**5) < (u[5]/u[3])**2 < F(232802, 10**5)
        z = (35+s)/47
        e = 9*z-7
        a = (4-5*z-2*s/47)/e
        assert F(55125, 10**5) < a < F(55126, 10**5)
        assert a/(1-a) < F(123, 100) and 1-a > F(4, 9)
    n = list(orbit(1, 4, 12))
    assert n[:4] == [5, 75, 924, 12420]
    assert [(n[i+4]-n[i]) % 256 for i in range(4)] == [56, 208, 48, 136]
    assert [((n[i+8]-2*n[i+4]+n[i])//2) % 128
            for i in range(4)] == [112, 80, 80, 112]
    for d in range(7, 16):
        mod = 2**d

        def image(x, y):
            out = set()
            for _ in range(2*mod):
                out.add((x+1)*(y+1)//2 % mod)
                x, y = step(x, y)
                x %= 2*mod
                y %= 2*mod
            return out

        prev = image(0, 3) | image(5, 5) | image(3, 4)
        cur = prev | image(1, 4)
        assert cur-prev == set(range(5, mod, 8))
        assert len(cur) == 3*mod//4 + len({x*x % (mod//16) for x in range(mod//16)})
        full = cur | image(1, 2) | image(-2, 3) | image(-1, 4)
        assert full == {x for x in range(mod)
                        if x % 8 != 1 or x % 32 == 1 or x % 128 == 113}


def check(M, k, case, initial):
    assert 3*k*k-M*M == 47 and gcd(M, k) == 1
    N = 2*M*k
    Z = 2*pow(k, -1, M)*k
    T = Z-1
    E = 9*Z-7*N
    L = 4*N-5*Z
    assert T*T % N == 1 and T*Z % N == Z
    assert E > 0 and 2*E < L < 3*E
    for r in range(initial, initial+5000):
        q = r+F(case, 2)
        c = T-q if not case else T-F(E-9, 2)+q
        assert c.denominator == 1
        c = int(c)
        origin = 5*Z if not case else 9*Z-F(E, 2)
        angle = (T*c+F(1, 2)-origin) % N
        if F(2, 5)*E <= angle <= F(1, 2)*E:
            break
    else:
        raise AssertionError("No suitable angle")
    e = T-c+F(3, 2)
    assert 1 < e and 1 < E-2*e
    # Circle in grid units. All moving jump positions are half-integers.
    lengths = [e, 0, 0, 0, E-2*e, 0, 0, 0, e]
    sites = [F(0)]
    for size in lengths:
        sites.append((sites[-1]+Z-size) % N)
    assert sites.pop() == 0
    x = {0: F(1, 2), N-1: F(1, 2)}
    for i in range(4):
        m = (c-1+i*Z) % N
        x[m] = x[(-1-m) % N] = 1
        assert sites[i+1] == m+F(1, 2) and sites[8-i] == N-sites[i+1]
    assert len(x) == 10 and sum(x.values()) == 9
    nu = {}
    for i in range(3):
        m = (T*c+i*Z) % N
        nu[m] = nu[(-m-1) % N] = F(1, 2) if i == 2 and not case else F(1)
    assert len(nu) == 6 and not set(nu) & set(x)

    def label(I, step):
        return sum(w for j, w in x.items() if (j-I) % N < step)-7

    ends = {0, N}
    for m in set(x) | set(nu):
        for h in (0, T, Z):
            ends.update(((m-h) % N, (m+1-h) % N))
        ends.update(((T*m) % N, (T*m) % N+1))
    ends = sorted(ends)
    cells = []
    for a, b in zip(ends, ends[1:]):
        ht, hz = label(a, T), label(a, Z)
        assert ht in (-1, 0, F(1, 2), 1)
        assert hz in (0, F(1, 2), 1)
        assert (ht == -1) == (T*a % N in nu)
        assert (ht == F(1, 2)) == (a in (0, N-T))
        assert (hz == F(1, 2)) == (a in (0, N-Z))
        assert hz == ht+x.get((a+T) % N, 0)
        assert ht == label(-a-T, T) and hz == label(-a-Z, Z)
        if ht not in (0, 1) or hz == F(1, 2):
            assert b-a == 1
        cells.append((a, b, ht, hz))
    assert sum((b-a)*hz for a, b, ht, hz in cells) == E
    assert sum((b-a)*ht for a, b, ht, hz in cells) == E-9

    for W, eta in ((1, 0), (0, 1)):
        slope = F(W+9*eta, E)
        V = [F(0)]
        for i, size in enumerate(lengths):
            V.append(V[-1]+W*(i == 4+4*case)+eta-slope*size)
        assert V.pop() == 0

        def value(t):
            u, i = min((((t-y) % N) or N, i) for i, y in enumerate(sites))
            v = V[i]+slope*u
            for m, w in nu.items():
                if 0 < (m+F(1, 2)-sites[i]) % N < u:
                    v -= W*w
            return (v+V[0])/2 if t % N == 0 else v

        def odd(t):
            return (value(t)-value(-t))/2

        transitions = F(0)
        for a, b, ht, hz in cells:
            for f in (value, odd):
                dz = f(a+Z)-f(a)
                assert dz == f(b-1+Z)-f(b-1)
                if hz == 0:
                    assert dz >= eta
            dx = odd(a+1)-odd(a)
            if a not in x:
                assert dx == slope-W*nu.get(a, 0)
            transitions += (b-a)*hz
        assert transitions == E

        # Integrate the continuous low intervals separately from the samples.
        area = F(0)
        for i in range(9):
            g = (sites[(i-5) % 9]-sites[i]) % N
            low = g-lengths[(i-5) % 9]
            base = W*(i == 4+4*case)+eta
            area += base*low
            for m, w in nu.items():
                for shift, sign in ((0, 1), (Z, -1)):
                    pos = (m+F(1, 2)-sites[i]-shift) % N
                    if pos < low:
                        area += sign*W*w*(low-pos)
        assert area == W*(L-E+2*e if not case else L-2*e)+eta*(N-E)
    return len(cells)


if __name__ == "__main__":
    distribution()
    print("Population ratios, differences and dyadic checks passed.")
    M, k = 1, 4
    total = placements = 0
    for j in range(1, 15):
        M, k = step(M, k)
        if j < 7:
            continue
        for case in (0, 1):
            for start in (k//7, 2*k, 9*k, 33*k):
                total += check(M, k, case, start)
                placements += 1
    print(placements, "placements and", total, "cut intervals verified.")
