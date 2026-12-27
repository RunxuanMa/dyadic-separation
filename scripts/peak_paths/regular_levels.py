"""Integer checks for RegularLevels, with a separate orbit enumeration.

The inequality test for the exceptional parameters is exhaustive.
The checks of the sequences of fractions and the motion correction
are regressions on finite instances of the analytic proofs.
"""
from math import gcd, isqrt

from frontier import quotient, sign
from levels import direct, parameters

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def small():
    total = 0
    for q in range(1, 13):
        for v in range(1+isqrt(3*q*q), 1+isqrt(3*(q+2)**2)):
            for d in (2, 3):
                for C in range(-3, 2):
                    if (d, C) == (2, 1) or (C*C-3) % d:
                        continue
                    total += 1
                    D, r = divmod(v*v-3*q*q, d)
                    h, r1 = divmod(C*q+v, d)
                    b, r2 = divmod(C*v+3*q, d)
                    if r or r1 or r2 or h <= q:
                        continue
                    assert sign(-b, h) < 0 or sign(D+b, -3*h) < 0
    print(total, "tuples checked with no additional exception")


def candidates(D, a):
    H, P, q, c = 0, -1, 1, 1
    levels, drops = [], []
    while True:
        h, p = H+q, P+c
        if D*D < 12*h*h:
            return levels, drops
        v = D*c+a*q
        b = D*p+a*h
        assert sign(-b, h) > 0 and sign(v, -q) > 0
        assert h*c-q*p == 1
        if sign(v, -q-4) < 0:
            if sign(D+b, -3*h) > 0:
                levels.append(h)
            if sign(v, -q-2) > 0:
                assert levels[-1] == h
                drops.append(h)
        j = quotient(v, -q, -b, h)
        H, P, q, c = h, p, q+j*h, c+j*p


def sample(Y):
    extra = {}
    for h in range(2, 1+isqrt(Y*Y//12)):
        b = isqrt(3*h*h)-1
        D = 3*h*h-b*b
        if (gcd(b, h) != 1 or D > Y or b <= h or sign(-b-3, h+1) >= 0
                or sign(D+b, -3*h) <= 0):
            continue
        key = parameters(b, h)
        assert key not in extra
        extra[key] = h
    n = n1 = neg = pos = hidden = 0
    for y in range(1, 1+isqrt(Y//2)):
        for x in range(1-y, y+1):
            if 3*y*y-x*x > Y or gcd(x, y) > 1:
                continue
            D, a = key = parameters(x, y)
            n += 1
            levels, drops = candidates(D, a)
            if D <= 1000:
                assert drops == direct(D, a)
            add = [extra.pop(key)] if key in extra else []
            assert levels == sorted(drops+add)
            assert D <= 47 or len(levels) <= 1
            signs = {sign(D+h*a+D*quotient(-h*a, h, D, 0), -5*h) for h in levels}
            n1 += bool(levels)
            neg += -1 in signs
            pos += 1 in signs
            hidden += bool(add)
    assert not extra
    print("D <=", Y, "orbits", n, "candidates", n1, "negative", neg,
          "positive", pos, "continuous", hidden)


def correction(M, k):
    # Test with integral input data, keeping all sums unnormalized.
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    assert T*T % N == 1 and T*Z % N == Z
    p = [((i*i*i) % 257)-(((-i) % N)**3 % 257) for i in range(N)]
    d2 = [(p[(i+T) % N]-p[i])**2 for i in range(N)]
    b = k
    G = [max(d2[(i+j) % N] for j in range(-b, b+1)) for i in range(N)]

    def variation(x):
        return sum(abs(v-x[i-1]) for i, v in enumerate(x))

    assert variation(G) <= variation(d2)
    assert sum(G) <= sum(d2)+2*b*variation(d2)
    m = sum(G)
    H = [-T*m+N*sum(G[i*T % N] for i in range(T))]
    for i in range(N):
        H.append(H[-1]+N*(G[(i*T+1) % N]-G[i*T % N]))
    assert H.pop() == H[0]
    assert sum(H) == 0 and variation(H) == N*variation(G)
    u = [0]
    for i in range(N):
        values = [G[(T*i+s*j) % N] for j in range(b) for s in (-1, 1)]
        assert min(values) >= d2[T*i % N]
        u.append(u[-1]+N*sum(values)-2*b*m)
    assert u.pop() == 0
    for i in range(N):
        assert u[-i] == -u[i]
        assert u[(i+T) % N]-u[i] == sum(H[(i+s*j*T) % N]
                                          for j in range(b) for s in (-1, 1))
    print((M, k), N, "correction and variation identities")


if __name__ == "__main__":
    small()
    sample(40000)
    for pair in [(18, 11), (21, 13), (50, 29), (83, 48), (69, 40)]:
        correction(*pair)
