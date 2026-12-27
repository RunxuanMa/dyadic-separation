"""Signed phase levels from AllLevels.md. Python integers only.

The exception lists are exhaustive. The two enumerations of primitive
orbits in the last test are independent sample checks of the general proof.
"""
from math import gcd, isqrt

from frontier import quotient, sign, classify

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def exceptions():
    first = []
    for w in (6, 7, 8):
        assert sign(w, -3) > 0 and sign(w, -5) < 0
        for D in range(2, w*w-2):
            if (w*w-3) % D == 0 and sign(D-w, 1) > 0:
                first.append((D, w))
    assert first == [(11, 6), (33, 6), (23, 7), (46, 7), (61, 8)]
    assert 33 % 4 not in {(3*y*y-x*x) % 4 for y in range(4) for x in range(4)}
    assert 46 % 3 == 61 % 3 == 1
    print("h = 1 candidates", first)
    found = []
    for q in range(1, 26):
        for w in range(1+isqrt(3*(q+2)**2), 1+isqrt(3*(q+4)**2)):
            for d in range(2, 10):
                D, r = divmod(w*w-3*q*q, d)
                if r:
                    continue
                for C in range(-6, 2):
                    if (d, C) == (2, 1) or (C*C-3) % d:
                        continue
                    h, r1 = divmod(C*q+w, d)
                    b, r2 = divmod(C*w+3*q, d)
                    if r1 or r2 or h <= q or sign(-b, h) <= 0 or sign(-b-D, h) >= 0:
                        continue
                    for c in range(1, q+1):
                        a, r3 = divmod(w-D*c, q)
                        p, r4 = divmod(h*c-1, q)
                        if r3 or r4 or p < 1 or (a*a-3) % D:
                            continue
                        if sign(-a, 1) > 0 and sign(-a-D, 1) < 0:
                            found.append((q, w, d, C, D, h, a))
    assert found == [
        (1, 6, 3, 0, 11, 2, -5),
        (1, 7, 2, -3, 23, 2, -16),
        (1, 7, 2, -1, 23, 3, -16),
        (2, 8, 2, -1, 26, 3, -9),
        (2, 9, 3, 0, 23, 3, -7),
        (3, 11, 2, -1, 47, 4, -12),
        (3, 12, 3, 0, 39, 4, -9)]
    print("exceptions for h >= 2", found)


def parameters(x, y):
    D = 3*y*y-x*x
    v = pow(x, -1, y)
    l = (1-v*x)//y
    a = x*l+3*y*v
    a += D*((1-a)//D)
    assert sign(-a, 1) > 0 and sign(-a-D, 1) < 0
    return D, a


def direct(D, a):
    # Direct test at every h < 2 theta, a consequence of (2).
    out = []
    for h in range(1, 1+isqrt(D*D//12)):
        p = quotient(-h*a, h, D, 0)
        if gcd(h, p) != 1:
            continue
        q = 1 if h == 1 else pow(-p, -1, h)
        c = 1 if h == 1 else (1+q*p)//h
        w = D*c+a*q
        if sign(w, -q-2) > 0 and sign(w, -q-4) < 0:
            out.append(h)
    return out


def samples(Y):
    extra = {(11, -5): [1, 2], (23, -16): [1, 2, 3], (23, -7): [3],
             (26, -9): [3], (39, -9): [4], (47, -12): [4]}
    ordinary = {}
    for h in range(2, Y+1):
        t = isqrt(3*h*h)
        for b in [t-1, t-2]:
            if b <= h or gcd(b, h) > 1 or 3*h*h-b*b > Y:
                continue
            if sign(-b-3, h+1) <= 0 or sign(-b-6, h+2) >= 0:
                continue
            key = parameters(b, h)
            assert key not in ordinary
            ordinary[key] = h
    cases = {}
    for y in range(1, isqrt(Y//2)+1):
        for x in range(1-y, y+1):
            if gcd(x, y) != 1 or 3*y*y-x*x > Y:
                continue
            key = D, a = parameters(x, y)
            assert key not in cases
            levels = extra.get(key, []) + ([ordinary[key]] if key in ordinary else [])
            if D <= 900:
                assert levels == direct(D, a)
            cases[key] = levels
            positive = []
            for h in levels:
                p = quotient(-h*a, h, D, 0)
                if sign(D+h*a+D*p, -5*h) > 0:
                    positive.append(h)
            H, p, c, q, flag = classify(x, y)
            assert positive == ([H+q] if flag else [])
    assert ordinary.keys() <= cases.keys()
    assert cases[23, -16] == [1, 2, 3, 4]
    assert cases[47, -12] == [4, 7]
    print("D <=", Y, "primitive orbits", len(cases),
          "with a signed drop", sum(bool(t) for t in cases.values()))


if __name__ == "__main__":
    exceptions()
    samples(40000)
