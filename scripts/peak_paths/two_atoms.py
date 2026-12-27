"""Integer and rational checks for TwoAtoms.md. No early jump is assumed.

The proof that all sufficiently large indices work uses Lemma 2 of that
note. The sample grids here are additional checks of the window conventions.
"""
from fractions import Fraction as Q
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Use the ordinary interpreter with assertions enabled.")

SEEDS = ((1, 2), (-2, 3), (3, 4))


def step(x, y):
    return 2*x+3*y, x+2*y


def population(x, y):
    assert not ((x+1)*(y+1)) % 2
    return (x+1)*(y+1)//2


def bounds():
    a, b = Q(173205080, 10**8), Q(173205081, 10**8)
    assert a*a < 3 < b*b
    for D, A, low, high, target in [(11, 5, 274, 275, 12), (23, 16, 163, 164, 15)]:
        z1, z2 = (A+a)/D, (A+b)/D
        t1, t2 = D/(4*b), D/(4*a)
        L1, L2 = 1-z2, 1-z1
        e1, e2 = 1-2*L2, 1-2*L1
        assert 0 < L1 < L2 < Q(1, 2) and t2*L2 < 1 < 2*t1*L1
        r1 = (2*t1*L1-1)/(t2*L2*z2*e2)
        r2 = (2*t2*L2-1)/(t1*L1*z1*e1)
        assert low < 100*r1 < 100*r2 < high
        assert D*a/128*31*r1 > target
    a1, a2, a3 = 3*a-2, 2*a+1, 3+4*a
    b1, b2, b3 = 3*b-2, 2*b+1, 3+4*b
    assert 0 < a1 < b1 < a2 < b2 < a3 < b3 < (2+a)*a1
    assert max((b2/a1)**2, ((2+b)*b1/a3)**2) < 2
    assert 49462 < 10000*(a3/b2)**2 < 10000*(b3/a2)**2 < 49463
    print("strict limiting jump bounds and three ratio bounds verified")


def windows(N, S, sites):
    # A site m participates iff i belongs to [m-S+1,m] modulo N.
    cuts = sorted({0, N} | {(m+1-t) % N for m in sites for t in (0, S)})
    count = 0
    for left, right in zip(cuts, cuts[1:]):
        values = [sum((m-i) % N < S for m in sites) for i in (left, right-1)]
        assert values[0] == values[1] and 1 <= values[0] <= 2
        count += values[0]*(right-left)
    assert count == 2*S
    return len(cuts)-1


def grids():
    blocks = tests = 0
    for (x, y), D, a in zip(SEEDS[:2], (11, 23), (5, 16)):
        M, k = x, y
        for j in range(51):
            assert gcd(M, k) == 1 and 3*k*k-M*M == D
            M, k = step(M, k)
            N = 2*M*k
            L, r = divmod(3*k+a*M, D)
            assert r == 0 and 0 < L < M and L*k % M == 1
            Z = 2*k*L
            T = Z-1
            assert T % (2*M) == 1 and T % (2*k) == 2*k-1
            assert T*T % N == 1 and Z*T % N == Z
            if j < 3:
                continue
            # Horizontal walk near a central row, then its exact reflection.
            i = M//2
            l = k//2 + (k//2-i) % 2
            R = (1-L*k)//M
            m = (L*k*i + R*M*l) % N
            assert m % (2*M) == i and m % (2*k) == l
            offset = min(range(min(isqrt(k), 512)),
                         key=lambda b: abs(4*((m+b*Z) % N)-N))
            c = (m+offset*Z) % N
            pair = (c, N-1-c)
            d = (pair[1]-c) % N
            assert min(d, N-d) > N-T
            for S in (Z, T):
                blocks += windows(N, S, pair)
            tests += 1
    print(tests, "placements,", blocks, "constant blocks")


def residues():
    rows = [
        ((3, 27, 304, 3978), (0, 8, 8, 16)),
        ((-2, 15, 161, 2058), (24, 8, 0, 0)),
        ((10, 114, 1435, 19425), (16, 8, 24, 16))]
    for (x, y), (first, shifts) in zip(SEEDS, rows):
        n = []
        for j in range(12):
            n.append(population(x, y))
            x, y = step(x, y)
        assert tuple(n[:4]) == first
        for r in range(4):
            assert (n[r+4]-n[r]) % 32 == shifts[r]
            assert (n[r+8]-2*n[r+4]+n[r]) % 64 == 32
    assert (n[7]-n[3]) % 256 == 144
    assert (n[11]-2*n[7]+n[3]) % 256 == 160
    for d in range(7, 18):
        mod = 2**d
        classes = set()
        for i, (a, b) in enumerate(SEEDS):
            x, y = a, b
            for j in range(mod):
                classes.add(population(x, y) % mod)
                x, y = step(x, y)
                x %= 2*mod
                y %= 2*mod
            assert (x, y) == (a % (2*mod), b)
            if i == 1:
                assert all(r in classes for r in range(mod)
                           if r % 8 in (0, 3, 6, 7) or r % 32 in (1, 10))
        assert classes == {r for r in range(mod)
                           if r % 8 in (0, 2, 3, 6, 7) or r % 32 == 1 or r % 128 == 113}
        assert 128*len(classes) == 85*mod
    print("difference table and dyadic residue classes through 2^17 verified")


if __name__ == "__main__":
    bounds()
    grids()
    residues()
