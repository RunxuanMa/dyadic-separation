"""Lower bound for the difference Phi(center) - Phi(131/250, 23/50).

Only integer operations and Fraction comparisons enter the certificate.
See CenterWeight.md for the estimates, including all error allowances.
"""
from fractions import Fraction as F
from math import isqrt, factorial

assert __debug__
S = 10**15
P = 3141592653589793
R = 1732050807568877
K, Q, H, U = 120, 16000, 4096, 1024
assert R*R < 3*S*S < (R+1)**2
assert K < 2*H and H & (H-1) == 0


def atan(x):
    v = sum(F((-1)**i, (2*i+1)*x**(2*i+1)) for i in range(16))
    return v, v + F(1, 33*x**33)


a, b = atan(5)
c, d = atan(239)
assert P < S*(16*a-4*d) < S*(16*b-4*c) < P+1
assert sum(F(1444, 1000)**k / factorial(k) for k in range(12)) > F(42361, 10000)
assert F(22361, 10000)**2 > 5 > F(2236, 1000)**2
pure = F(1652, 1000)*(2*F(24, 1000)**2 + F(2, 3)*F(4, 100)**2)


def cosine(p, q):
    p %= q
    t = 2*min(p, q-p)
    v = S
    for j in range(30, 0, -2):
        v = S - (v*(P*t)**2)//((S*q)**2*j*(j-1))
    return min(S, max(-S, v))


def entries():
    B = 2*H
    ind = range(1, B, 2)
    w = [isqrt((S*x*B**2)**2 // (x*x+B*B)**3) for x in ind]
    sine = [cosine(p-B//4, B) for p in range(B)]
    vals = {}
    for n in range(1, K+1):
        shifts = [n*x for x in ind]
        src = [g*sine[x % B]*B//(2*P) for x, g in zip(shifts, w)]
        base = 2*(sum(w) - sum(a//x for a, x in zip(src, shifts)))
        for m in range(1, K+1):
            off = m*B
            v = base + sum(a//(x+off) + a//(x-off)
                           for a, x in zip(src, shifts))
            vals[m, n] = v//B
    return vals


def integrals():
    v = entries()
    # Error for a single ordered triangle, in units of 1/S.
    e = {m: (10+8*m)**2*S//(24*H*H) + 2 + 1000*H for m in range(1, K+1)}
    for m in range(1, K+1):
        for n in range(1, K+1):
            u = v[m, n]+v[n, m]
            yield m, n, u-e[m]-e[n], u+e[m]+e[n]

    # One index large: integrate the small frequency, discard the large cosine.
    assert F(14142, 10000)**2 < 2 < F(14143, 10000)**2
    assert sum(F(7**i, factorial(i)) for i in range(18)) > 7*K
    err = 16*S//(7*K)+1
    for n in range(1, K+1):
        lo = 5857*S//10000 - 51*S//(1000*n*n) - 1 - err
        hi = 5858*S//10000 + err
        for m in range(K+1, Q+1):
            yield m, n, lo, hi
            yield n, m, lo, hi


def mixed():
    c = [cosine(i, 250) for i in range(250)]
    total = 0
    # For the difference of two cosines use the center sign and magnitude.
    for m, n, lo, hi in integrals():
        assert 0 < lo <= hi < 2*S
        arg = 131*m
        sign = 1-2*((m+n) % 2)
        den = m*m*n*n*(m*m-3*n*n)
        val = 0
        for t in (1, -1):
            diff = sign*S - c[(arg+t*115*n) % 250]
            num = -2*((m*m-n*n)*R-t*2*m*n*S)*diff
            val += num*S**4//(den*R*P**4)
        # Total error of both floor approximations with cos, pi, sqrt(3).
        val -= 500
        total += val*(lo if val > 0 else hi)//S
    return F(total, S)


def tail():
    # Both indices > K, m >= 3n or n >= m. Also the extreme outer strips.
    easy = F(6, K*K) + F(24, Q)
    # Both > K and n<m<3n.
    total = 0
    for n in range(K+1, U):
        for m in range(n+1, 3*n):
            total += 5*S//(n*n*abs(m*m-3*n*n))+1
    # Dyadic blocks starting with U and above.
    assert U == 1024
    assert sum(F(9**i, factorial(i)) for i in range(15)) > 4*U
    hard = F(total, S)+F(45, U*U)*(F(4, 3)*10+F(4, 9))
    return F(16, 1000)*(easy+hard)


if __name__ == '__main__':
    t, m = tail(), mixed()
    print("pure cost <=", float(pure), "mixed retained >=", float(m),
          "tail cost <=", float(t), "gap >=", float(m-t-pure))
    assert m-t-pure > F(14, 100000)
