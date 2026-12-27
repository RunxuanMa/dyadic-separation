"""Integer checks for CycleCounts, CycleGrids and CycleWindows.

The exception tests are exhaustive. The two independent orbit counts,
grid indexing and variance examples are regression checks only.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, isqrt

from frontier import quotient, sign
from levels import parameters

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def exceptions():
    rows = []
    extra = []
    for g in range(2, 26):
        for q in range(1, 26//g+1):
            for v in range(isqrt(3*q*q)+1, isqrt(3*(q+4)**2)+1):
                if sign(g*v, -g*q-4) >= 0:
                    continue
                drop = sign(g*v, -g*q-2) > 0
                for ds in range(2, 10):
                    d, rd = divmod(v*v-3*q*q, ds)
                    if rd:
                        continue
                    for C in range(-6, 2):
                        if (ds, C) == (2, 1) or (C*C-3) % ds:
                            continue
                        h, r1 = divmod(C*q+v, ds)
                        b, r2 = divmod(C*v+3*q, ds)
                        if r1 or r2 or h <= q or sign(-b, h) < 0:
                            continue
                        if not drop:
                            if sign(g*d+b, -3*h) > 0:
                                extra.append((g, q, v, ds, C, d, h, b))
                            continue
                        if sign(-b-d, h) >= 0:
                            continue
                        for c in range(1, q+1):
                            a, r3 = divmod(v-d*c, q)
                            p, r4 = divmod(h*c-1, q)
                            if r3 or r4 or p <= 0 or (a*a-3) % d:
                                continue
                            if sign(-a, 1) > 0 and sign(-a-d, 1) < 0:
                                rows.append((g, q, v, ds, C, d, h, a))
    assert rows == [(2, 1, 5, 2, -1, 11, 2, -6)]
    assert not extra
    print("additional orders above one", rows)
    possible = []
    for g in range(2, 6):
        for v in range(2, 6):
            if sign(g*v, -g-4) >= 0:
                continue
            for d in range(2, v*v-2):
                if (v*v-3) % d or sign(d-v, 1) <= 0:
                    continue
                if d % 9 in {(3*y*y-x*x) % 9 for x in range(9) for y in range(9)}:
                    possible.append((g, d, v))
    assert possible == [(2, 2, 3), (2, 3, 3), (2, 11, 5),
                        (3, 2, 3), (3, 3, 3), (4, 2, 3), (4, 3, 3),
                        (5, 2, 3), (5, 3, 3)]
    print("first-step possibilities with g >= 2", possible)


def steps(g, d, a):
    """Directly recover levels from the signed quadratics."""
    out = []
    hits = []
    H, P, q, c = 0, -1, 1, 1
    while True:
        h, p = H+q, P+c
        if 12*h*h > (g*d)**2:
            return out, hits
        b, v = d*p+h*a, d*c+q*a
        assert sign(-b, h) > 0 and sign(v, -q) > 0 and h*c-p*q == 1
        if sign(g*v, -g*q-4) < 0:
            if sign(g*d+b, -3*h) > 0:
                hits.append(h)
            if h == 1 and g % 2 == 0:
                # The modified first step uses theta*(1-z/2).
                w = g*(2*d+a)
                if sign(w, -g-4) > 0 and sign(w, -g-8) < 0:
                    out.append(h)
            elif sign(g*v, -g*q-2) > 0:
                out.append(h)
        j = quotient(v, -q, -b, h)
        H, P, q, c = h, p, q+j*h, c+j*p


def sample(Y):
    expected = {(1, 11, -5): [1, 2], (1, 23, -16): [1, 2, 3],
                (1, 23, -7): [3], (1, 26, -9): [3], (1, 39, -9): [4],
                (1, 47, -12): [4], (2, 3, 0): [1], (2, 11, -6): [2],
                (3, 2, 1): [1], (3, 3, 0): [1], (4, 2, 1): [1],
                (5, 2, 1): [1], (5, 3, 0): [1]}
    candidates = {}
    for H in range(1, 3+isqrt(Y*Y//12)):
        for B in range(isqrt(3*H*H)-2, isqrt(3*H*H)+1):
            D = 3*H*H-B*B
            if B <= H or D > Y or sign(-B-6, H+2) >= 0:
                continue
            g = gcd(B, H)
            key = (g, *parameters(B//g, H//g))
            if sign(-B-3, H+1) > 0:
                expected.setdefault(key, []).append(H//g)
            if D > 75 and sign(D+B, -3*H) > 0:
                assert key not in candidates
                candidates[key] = H//g
    counts = Counter()
    for y in range(1, isqrt(Y//2)+1):
        for x in range(1-y, y+1):
            D = 3*y*y-x*x
            if D > Y:
                continue
            g = gcd(x, y)
            key = g, d, a = (g, *parameters(x//g, y//g))
            out, hits = steps(*key)
            assert expected.pop(key, []) == out, (key, out)
            if D > 75:
                assert hits == ([candidates.pop(key)] if key in candidates else [])
            counts[len(out)] += 1
    assert not candidates and not expected
    print("D <=", Y, "all orbits", counts.total(), "by limit drops", sorted(counts.items()))


def labels():
    for M in range(2, 30):
        for k in range(2, M+1):
            g = gcd(M, k)
            N = 2*M*k//g
            L = pow(k//g, -1, M//g)
            T = 2*L*(k//g)-1

            def pos(a, b):
                return ((b+(1-T)*a) % (2*M), (b-(T+1)*a) % (2*k))

            for a in range(g):
                for b in range(N):
                    x, y = pos(a, b)
                    assert pos(a, b+1) == ((x+1) % (2*M), (y+1) % (2*k))
                    assert pos(a+1, b+T) == ((x+1) % (2*M), (y-1) % (2*k))
                    assert pos((b-T*a) % g, (T*b+(1-T*T)*a) % N) == (x, -y % (2*k))
    for p in (2, 3, 5, 7, 11, 13, 17):
        freq = Counter(((u+1)*(v+1)+1)//2 % p for u in range(2*p) for v in range(2*p))
        if p == 2:
            assert freq[0] == 10
        else:
            for b in range(p):
                assert freq[b] == 4*(p-1)+3*p*(b == 0)+p*(2*b % p == 1)
    print("finite reflections, step sizes and congruence laws checked")


def two_layers():
    # Check the exact formula on rational endpoint realizations.
    count = 0
    for m in range(3, 31):
        for a in range(1, m):
            if gcd(a, m) != 1:
                continue
            z = F(a, m)
            u = z/2
            v = u+F(1, 2)
            for j in range(1, 51):
                R = F(j, 50)/u
                gamma = min(F(1, 2), 1/R-u)
                score = R**2*(u*(1-u)+max(0, gamma**2-2*u*gamma))
                t = 2*gamma
                d1 = u*(1-t/2)**2 + F(1, 2)*(t/2)**2 + (1-v)*(t/2)**2-u*u
                assert R**2*max(u*(1-u), d1) == score
            for h in range(1, m):
                delta = (h*z) % 1
                b = -delta/2
                x = Counter([F(0)]+[(b+j*z) % 1 for j in range(1, h)])
                y = Counter((b+u+j*z) % 1 for j in range(h))
                assert all(x[-t % 1] == x[t] for t in x)
                assert all(y[-t % 1] == y[t] for t in y)
                assert Counter({(t-u) % 1: c for t, c in y.items()})+Counter([F(0)]) == x+Counter([b % 1])
                count += 1
    print(count, "reflected binary windows and first-step mixtures checked")


if __name__ == "__main__":
    exceptions()
    labels()
    two_layers()
    sample(40000)
