"""Integer checks for populations on the full parameter 39 orbit.

The proofs for arbitrary indices and moduli are in Populations.md.
Uses moving.run to check every change of all three sparse window sums on
several grids with odd k. This does not compute J for the early terms.
"""
from math import gcd
from collections import Counter

from moving import run

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def step(M, k):
    return 2*M + 3*k, M + 2*k


def data():
    M, k = 3, 4
    tests = blocks = 0
    terms = []
    for j in range(200):
        assert 3*k*k-M*M == 39
        assert gcd(M, k) == 1 and M % 2 == 1 - j % 2
        n = (M+1)*(k+1)//2
        assert 2*n == (M+1)*(k+1)
        if terms:
            # n_j < (7+4 sqrt(3)) n_{j-1}
            r = n-7*terms[-1]
            assert 0 < r and r*r < 48*terms[-1]**2
        terms.append(n)
        N = 2*M*k
        L, R = (3*k+9*M)//39, (-9*k-M)//39
        assert L*k+R*M == 1 and M*L+3*k*R == -9
        Z = 2*k*L
        T = Z-1
        assert 4* (N//4) == N
        assert (Z//2 - 1) % M == 0 and (Z//2) % k == 0
        assert (N//4) % (M if k % 2 == 0 else k) == 0
        assert (T*T-1) % N == 0 and (T*Z-Z) % N == 0
        c0 = (N-3*Z)//2
        assert (c0+3) % M == 0 and c0 % k == 0
        assert (T*c0-c0) % N == 0
        if j in range(9, 22, 2):
            for a, b in [(1, 5), (89, 200), (12, 25), (1, 1),
                         (13, 7), (52, 1)]:
                NN, c, sizes = run(M, k, a*k//b)
                assert NN == N and c >= c0
                tests += 1
                blocks += sum(sizes)
        M, k = step(M, k)
    assert terms[:6] == [10, 114, 1435, 19425, 268474, 3731610]
    print("full orbit:", len(terms), "indices")
    print("odd k:", tests, "placements,", blocks, "constant blocks")
    return terms


def dyadic(terms):
    for r in range(4):
        a = terms[r::4]
        for order in range(1, len(a)):
            a = [y-x for x, y in zip(a, a[1:])]
            assert a[0] % 2**(3*order-1) == 0
            if order == 1:
                assert a[0] % 32 == (16, 8, 24, 16)[r]
            if order == 2:
                assert a[0] % 64 == 32
    print("first two differences and divisibility through order 49")
    for d in range(4, 19):
        mod = 1 << d
        M, k = 3, 4
        visits = [Counter() for _ in range(4)]
        for j in range(mod):
            n = ((M+1)*(k+1)//2) % mod
            visits[j % 4][n] += 1
            M, k = step(M, k)
            M %= 2*mod
            k %= 2*mod
        assert (M, k) == (3, 4)
        assert visits[1] == Counter(list(range(2, mod, 8))*2)
        assert visits[2] == Counter(list(range(3, mod, 8))*2)
        squares = {y*y % (mod//16) for y in range(mod//16)}
        assert len(squares) == 1 + sum(2**max(0, a-3)
                                       for a in range(d-4, 0, -2))
        for r in (0, 3):
            assert len(visits[r]) == len(squares)
        assert set(visits[0]) <= set(visits[1])
        assert all(i % 16 == 1 for i in visits[3])
        assert len(sum(visits, Counter())) == mod//4 + len(squares)
        if d in (4, 8, 12, 18):
            print("mod", mod, "classes", len(sum(visits, Counter())))


def prime_samples():
    # Check the elementary fibre bound, including both signs of the
    # quadratic character of 3, without constructing a field extension.
    count = 0
    for p in range(5, 1000, 2):
        if p == 13 or any(p % j == 0 for j in range(3, p, 2)):
            continue
        seen = Counter()
        M, k = 3, 4
        for period in range(1, p+2):
            n = (M+1)*(k+1)*pow(2, -1, p) % p
            seen[n] += 1
            assert (3*(2*n-M-1)**2-(M*M+39)*(M+1)**2) % p == 0
            M, k = step(M, k)
            M %= p
            k %= p
            if (M, k) == (3, 4):
                break
        else:
            raise AssertionError("unexpected period")
        assert max(seen.values()) <= 4
        assert ((p-1) if pow(3, (p-1)//2, p) == 1 else (p+1)) % period == 0
        count += 1
    print("prime checks:", count)


if __name__ == "__main__":
    dyadic(data())
    prime_samples()
