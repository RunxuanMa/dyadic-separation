"""Integer replay for PhaseFrontier §§4,8 and the parity calculation in WholePeak.

The exceptional list is exhaustive. The sample of primitive seeds, the Pell
family and the population sequence are regression checks on analytic formulae.
No floating point arithmetic or external packages.
"""
from math import gcd, isqrt


def exceptions():
    found = []
    for q in range(1, 10):
        for w in range(1 + isqrt(3*q*q), 1 + isqrt(3*(q+4)**2)):
            norm = w*w - 3*q*q
            for d in range(2, norm+1):
                if d % 3 == 1 or norm % d:
                    continue
                D = norm // d
                if 48*(2*q+1)**2 < D*D:
                    assert D < 12*q+24
                    found.append((q, w, d, D))
    assert found == [(1, 7, 2, 23), (2, 10, 2, 44), (7, 19, 2, 107)]
    assert (19 * pow(107, -1, 7)) % 7 == 6
    assert pow(6, -1, 7) == 6
    assert 48*20**2 > 107**2
    print("exhaustive exceptions", found)


def sign(u, v):
    """Sign of u + v sqrt(3)."""
    if not u or not v or u*v > 0:
        return ((u+v) > 0) - ((u+v) < 0)
    return 1 if (u > 0) == (u*u > 3*v*v) else -1


def quotient(a, b, c, d):
    """Floor of (a+b sqrt(3)) / (c+d sqrt(3)) for positive denominator."""
    assert sign(c, d) == 1

    def ok(j):
        return sign(a-j*c, b-j*d) >= 0

    low, high = 0, 1
    assert ok(low)
    while ok(high):
        low, high = high, 2*high
    while high > low+1:
        mid = (high+low)//2
        if ok(mid):
            low = mid
        else:
            high = mid
    return low


def classify(x, y):
    D = 3*y*y-x*x
    assert D > 0 and y > 0 and gcd(x, y) == 1
    v = pow(x, -1, y)
    l = (1-v*x)//y
    a = x*l + 3*y*v
    # z = (Z+sqrt(3))/D, with floor computed exactly, including D=2.
    Z = -a - D*((1-a)//D)
    assert sign(Z, 1) > 0 and sign(D-Z, -1) > 0
    H, p, c, q = 1, 0, 1, quotient(D, 0, Z, 1)
    while True:
        # D*delta = u + H sqrt(3), D*L = w - q sqrt(3).
        u, w = H*Z-D*p, D*c-q*Z
        assert H*c-q*p == 1
        assert sign(w, -q) > 0 and sign(u-w, H+q) > 0
        if sign(w, -q-4) < 0:
            break
        H, p = H+q, p+c
        j = quotient(w, -q, H*Z-D*p, H)
        q, c = q+j*H, c+j*p

    h = H+q
    d, rem = divmod(w*w-3*q*q, D)
    assert not rem and d >= 2 and d % 3 != 1
    if 48*h*h < D*D:
        assert sign(w, -q-2) > 0
    # The sign of mu_h is that of D*(1-delta_h)-4*h sqrt(3).
    positive = sign(D-u+w, -5*h) > 0
    if positive:
        assert sign(D-u, -5*H) > 0
        assert h*h*48 < D*D
    return H, p, c, q, positive


def samples():
    seeds = [(x, y) for y in range(1, 60) for x in range(1-y, y+1)
             if gcd(x, y) == 1]
    n = 0
    for x, y in seeds:
        result = classify(x, y)
        assert result == classify(2*x+3*y, x+2*y)
        n += result[-1]
    assert classify(3, 4) == (1, 0, 1, 3, True)
    print("sample", len(seeds), "seeds,", n, "positive secondary levels")

    A, B = 1, 0
    for i in range(1, 51):
        A, B = 2*A+3*B, A+2*B
        H, p, c, q, secondary = classify(-1, 16*B)
        assert (H, p, c, q) == (16*A*B-B, A, A+3*B, 16*B*(A+3*B)-A-B)
        assert secondary
    print("family of §8, first 50 seeds checked")


def parity():
    M, k = 3, 4
    for j in range(1000):
        n = (M+1)*(k+1)//2
        assert 3*k*k-M*M == 39 and k % 4 == 0
        assert n % 4 == 2+j % 2
        if j < 3:
            assert n == (10, 1435, 268474)[j]
        M, k = 7*M+12*k, 4*M+7*k
    print("parameter 39, first 1000 population residues checked")


if __name__ == "__main__":
    exceptions()
    samples()
    parity()
