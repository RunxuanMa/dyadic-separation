"""Direct nodal and score checks at four sizes for CrossFold.md."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent
FOLD = run_path(str(ROOT / "check_cross_fold.py"))
FRONT = run_path(str(ROOT / "check_front_examples.py"))
H = FRONT['H']
Pol = FOLD['Pol']
pos = FOLD['pos']
one = FOLD['constant'](1)
r = Pol({0: (0, 1)})

# Constant polynomials are elements of Q(sqrt(3)).
def inverse(x):
    a, b = x.d[0]
    return Pol({0: (a, -b)}) / (a*a-3*b*b)


def positive(x):
    return bool(x.d) and pos(*x.d[0])


def floor_coord(x):
    a, b = x.d.get(0, (0, 0))
    f, g = F(a*H), F(b*H)
    # Put over a common denominator before taking the integer square root.
    t = f.numerator*g.denominator
    u = g.numerator*f.denominator
    v = isqrt(3*u*u)
    return (t + (v if u >= 0 else -v-1)) // (f.denominator*g.denominator)


def endpoints(i, m):
    if i <= 5 or m-i <= 5:
        return [(i if i <= 5 else 19+i-m, F(1))]
    lo, hi = 4+i%2, m-5+i%2
    return [(lo, F(hi-i, hi-lo)), (19+hi-m, F(i-lo, hi-lo))]


def check(m, k, length, gain):
    M = 2*m+1
    D = M*M-3*k*k
    n = (m+1)*(k+1)
    assert k%2 == m%2 == 1 and m >= 19
    P = M-r*k
    T = k+2+r
    W, Q = r*T+P, T-r*P
    G, K = (T*W+P*Q)*(T*W-P*Q), m*k*P*Q-T*W
    p, q = P*inverse(T), Q*inverse(W)
    assert positive(K) and positive(p) and positive(one-10*p)
    zinv = M+k*r
    z = P/D
    assert (zinv*z-one).d == {}
    powers = {0: one}
    for i in range(1, 24):
        powers[i] = powers[i-1]*z
        powers[-i] = powers[1-i]*zinv
    scale = inverse(2*T*T*W*G*K)
    calc = FOLD['forces'](D)
    vals = {}
    for name, i, j in FOLD['faces']():
        series = calc(name, i, j)
        weight = sum(powers[e]*Pol({0: ab}) for e, ab in series.d.items())*scale
        assert positive(weight)
        vals[name, i, j] = weight

    def weight(name, i, j):
        return sum(vals[name, a, b]*(c*d) for a, c in endpoints(i, m)
                   for b, d in endpoints(j, k))

    forces = [[Pol({}), Pol({})] for _ in range(n)]
    def edge(i, j, di, dj, ax, ay):
        start = j*(m+1)+i
        end = (j+dj)*(m+1)+i+di
        for axis, component in enumerate((ax, ay)):
            forces[start][axis] -= component
            forces[end][axis] += component

    X = []
    den = m+(one-r*p)/2
    norm = inverse(den)
    for j in range(k+1):
        for i in range(m+1):
            e, f = (-1)**i, (-1)**j
            node = forces[j*(m+1)+i]
            if i == m*(j%2):
                node[0] += f*weight('x', i, j)
            if j == k*(1-i%2):
                node[1] -= e*weight('y', i, j)
            if i < m:
                h = weight('h', i, j)
                edge(i, j, 1, 0, h, -e*p*h)
            if j < k:
                w = weight('w', i, j)
                edge(i, j, 0, 1, f*q*w, w)
            if 1 <= i <= m-2 and 1 <= j <= k-2 and (i+j)%2:
                edge(i, j+i%2, 1, e, (one+r*p)/2, e*(r-p)/2)
            x = (i+(j%2)*(one-r*p)/2)*norm
            y = (j*(r+p)/2+(1-i%2)*p)*norm
            X.append((floor_coord(x), floor_coord(y)))
    assert all(not a.d and not b.d for a,b in forces)

    points, L = FRONT['make'](m, k, 0, length)
    FRONT['verify'](points, L, n)
    assert positive(H*H*den*den-L*L*(1+p*p))
    Y = [(x*H//L, y*H//L) for x, y in points]

    # Each integer norm differs from the true scaled length by <3.
    result = 0
    for i, ((x,y), (a,b)) in enumerate(zip(X, Y)):
        for j in range(i):
            u,v = X[j]
            c,d = Y[j]
            result += isqrt((a-c)**2+(b-d)**2)-isqrt((x-u)**2+(y-v)**2)-6
    assert result >= gain*H
    print(n, 'sites,', n*(n-1)//2, 'pairs, exact equilibrium, gain >=', gain)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so assertions are enabled.')
    check(23, 27, "23.492703447887", 4)
    check(25, 29, "25.472556433685", 114)
    check(37, 43, "37.487992797217", 219)
    check(49, 57, "49.495605055798", 334)
