"""Integer enclosure for the comparison in CornerExclusions.md."""
from fractions import Fraction as F
from math import isqrt

assert __debug__
S = 10**15
pi = 3141592653589793
s = isqrt(3*S*S)


def atan_inv(x):
    a = sum(F((-1)**i, (2*i+1)*x**(2*i+1)) for i in range(16))
    return a, a+F(1, 33*x**33)


lo, hi = atan_inv(5)
low, high = atan_inv(239)
assert pi < S*(16*lo-4*high) < S*(16*hi-4*low) < pi+1


def cos_turn(p, q):
    p %= q
    t = 2*min(p, q-p)
    v = S
    for j in range(30, 0, -2):
        v = S - (v*(pi*t)**2)//((S*q)**2*j*(j-1))
    return min(S, max(-S, v))


def sqrt(x):
    return F(isqrt(x.numerator*S*S//x.denominator), S)


def asinh(x):
    assert 0 <= x <= 3
    u = x/(1+sqrt(1+x*x))
    assert u < F(73, 100)
    # 2 atanh(u), 60 terms, with truncation below 1/S.
    return 2*sum(F(int(u**(2*i+1)*S/(2*i+1)), S) for i in range(60))


def primitive(x):
    if not x:
        return 0
    return ((3-2*x*x)*x*sqrt(1+x*x)+asinh(x)
            +4*x**3*asinh(1/x)+2*x**4)/12


def pure(x, y):
    mean = (sqrt(F(2))+2+5*asinh(F(1)))/15
    return 4*(primitive(x)+primitive(1-x)-mean) + \
        F(4, 3)*(primitive(y)+primitive(1-y)-mean)


X, Y, Q = 512, 479, 1000
c0 = int(S*pure(F(0), F(0)))
c1 = int(S*pure(F(X, Q), F(Y, Q)))
error = 10000
K, A, L = 80, 1024, 8192
cos = [cos_turn(j, Q) for j in range(Q)]


def triangle(n):
    # Composite Simpson for t in [0,1]. Only a removable pole at nt=m.
    N = 32*(n+2)
    data = []
    for j in range(1, N+1):
        jn = j*n
        z = isqrt(S*S*(N*N+j*j))
        w = j*N*N*S**4//z**3
        sine = cos_turn(N-4*jn, 4*N)
        weight = 1 if j == N else 2+2*(j % 2)
        data.append((weight*w, jn*jn, sine*N**3*S, 2*pi*jn))

    def entry(m):
        mm = m*m
        d = mm*N*N
        total = 0
        for w, a, b, c in data:
            value = -S//2 if d == a else mm*b//(c*(d-a))
            total += w*(S-value)
        return total//(3*N*S)
    return [0]+[entry(m) for m in range(1, K+1)]


parts = [None]+[triangle(n) for n in range(1, K+1)]
iso = (2*S-isqrt(2*S*S))
# Coefficients before multiplying by I_mn. Use the same bounds for both points.
for n in range(1, L+1):
    max_m = L if n <= K else 3*n-1 if n <= A else K
    for m in range(1, max_m+1):
        if m > K and n > K and m <= n:
            continue
        den = (m*m-3*n*n)*(m*n)**2*s*pi**4
        base = (m*m-n*n)*s
        skew = 2*m*n*S
        p = -2*(base-skew)*S**5//den
        q = -2*(base+skew)*S**5//den
        if m <= K and n <= K:
            I = parts[n][m]+parts[m][n]
            err = 35*S//10**6
        else:
            I = iso
            err = 27*S//1000+S*51//(1000*min(m, n)**2)
        c0 += (p+q)*I//S
        c1 += (p*cos[(m*X+n*Y) % Q]+q*cos[(m*X-n*Y) % Q])*I//(S*S)
        error += (abs(p)+abs(q))*err//S+100
# Regions outside the sum. The first term also covers both coordinates > K
# in the non-comparable range. In the comparable range n>A use 6/n^2.
tail = F(8, 1000)*(F(6, K*K)+F(24, L)+F(6, A))
delta = F(error, S)+tail
a0 = F(c0, S)
a1 = F(c1, S)
print("Pure and mixed at the corner and at (512,479)/1000:",
      float(a0), float(a1))
print("Absolute error at either point:", float(delta))
print("Upper bound for 1+Phi(0)/(-min Phi):", float(1+(a0+delta)/(-a1-delta)))
assert a0-delta > F(65690, 100000) and a0+delta < F(65721, 100000)
assert a1+delta < -F(34, 100)
assert a0+delta+F(19282, 10000)*(a1+delta) < 0
print("Verified 2.64 < 1+Phi(0)/(-min Phi) < 2.9282, using -min Phi < 0.4.")
