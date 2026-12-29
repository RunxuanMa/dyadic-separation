"""Integer SOS replay for a triangular disk of 120 unit-separated points.
Run with python3 -S -B scripts/check_j120_disk.py from the repository root.
The data contain Gram entries and nonnegative multipliers, no optimizer.
"""
import base64
import bz2
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm, prod
from pathlib import Path

from check_j120_moments import LABELS, patches, monomials, pos_def

U = 10**6
L = F(9643434, U)
R, RW = F(72, 100), F(72, 100)
h = F(13, 20)
d, dw = 2*R, 2*RW
A = lcm(U**3, h.numerator)
D = 10**9
TOT = A*A*D
P = [(L/2+F(2*i-19, 4), L/2+F(433*(2*j-11), 1000))
     for i, j in LABELS]


def up(x):
    return -((-x.numerator)//x.denominator)


def iscale(x, b):
    y = b*x
    assert y.denominator == 1
    return int(y)


def coeffs():
    # Check both endpoints of each squared side length via the four
    # unordered corners of the box and check all angular coefficients.
    alpha = F(866025, U)
    assert 4*alpha**2 < 3
    c, f, g, b, w = (F(x, U) for x in
                     (124159, 1036147, 35517, 694444, 409836))
    fw = f
    assert 1 <= dw <= d and 2 <= d*d < 3
    assert c > 0 and f > 0 and g >= 0 and fw > 0
    assert f*f >= d*d-1 and g*g*(d*d-1) >= (d*d/2-1)**2
    assert fw*fw >= dw*dw-1 and 0 < b*dw <= 1 and 0 < w*(d+1) <= 1
    for k in range(4):
        x, y, z = [1]*(3-k)+[d*d]*k
        assert 2*(x*y+x*z+y*z)-x*x-y*y-z*z >= 4*(alpha+c*(x+y+z-3))**2
    return alpha, c, f, g, b, w, fw


def const(x):
    return {(): x}


def plus(*polys):
    p = defaultdict(int)
    for a in polys:
        for m, v in a.items():
            p[m] += v
    return dict(p)


def times(a, v):
    return {m: x*v for m, x in a.items()}


def minus(a, b):
    return plus(a, times(b, -1))


def accumulate(p, a, b, wt):
    for m, v in a.items():
        t = wt*v
        for n, u in b.items():
            p[tuple(sorted(m+n))] += t*u


def multiply(a, b):
    p = defaultdict(int)
    accumulate(p, a, b, 1)
    return dict(p)


def dot(a, b):
    return plus(*(multiply(x, y) for x, y in zip(a, b)))


def coord(i, k):
    return {(): P[i][k], (2*i+k,): h}


def interval(i, k):
    m, n = (i % 10, 9) if k == 0 else (i//10, 11)
    return (max(0, L-RW-(n-m)*d)-P[i][k])/h, (min(L, RW+m*d)-P[i][k])/h


def wall(i, j):
    if i//10 == j//10 and i//10 in (0, 11):
        return 1
    if i % 10 == j % 10 and i % 10 in (0, 9):
        return 0
    return None


def factors(tri):
    alpha, c, f, g, b, w, fw = coeffs()
    out = []
    for i in tri:
        for k in range(2):
            lo, hi = interval(i, k)
            out.extend([{(): -lo, (2*i+k,): 1}, {(): hi, (2*i+k,): -1}])
    edges = []
    lengths = []
    for i, j in combinations(tri, 2):
        side = wall(i, j)
        v = [minus(coord(j, k), coord(i, k)) for k in range(2)]
        edges.append(v)
        u = dot(v, v)
        lengths.append(u)
        r = d if side is None else dw
        out.extend([minus(u, const(1)), minus(const(r*r), u)])
        if side is not None:
            y = v[1-side]
            ab = plus(coord(i, side), coord(j, side))
            if P[i][side] > L/2:
                ab = minus(const(2*L), ab)
            out.extend([minus(y, const(b)), minus(times(y, fw), ab)])
    e1, e2, e3 = edges
    q = minus(multiply(e1[0], e2[1]), multiply(e1[1], e2[0]))
    assert q[()] != 0
    if q[()] < 0:
        q = times(q, -1)
    z = plus(*lengths, const(-3))
    out.extend([minus(q, plus(const(alpha), times(z, c))),
                minus(times(q, d), plus(const(1), times(z, w)))])
    for t in (dot(e1, e2), dot(e2, e3), times(dot(e1, e3), -1)):
        out.extend([minus(times(q, f), t), plus(times(q, g), t)])
    return [{m: iscale(x, A) for m, x in pol.items()} for pol in out]


def score():
    out = defaultdict(int)
    out[()] = iscale((120*497933-40602038)*F(1, 10000), TOT)
    for i in range(120):
        s = [minus(coord(i, k), const(L/2)) for k in (0, 1)]
        q = dot(s, s)
        xy = multiply(*s)
        v = minus(times(q, F(10383881, 10**7)),
                  times(plus(multiply(q, q), times(multiply(xy, xy), 4)),
                        F(1192616, 10**9)))
        for m, x in v.items():
            out[m] += iscale(x, TOT)
    return out


def gram(v, basis):
    n = len(basis)
    assert len(v) == n*(n+1)//2
    a = [[0]*n for _ in range(n)]
    out = defaultdict(int)
    k = 0
    for j, t in enumerate(basis):
        for i in range(j+1):
            x = a[i][j] = v[k]
            out[tuple(sorted(t+basis[i]))] += x if i == j else 2*x
            k += 1
    pos_def(a)
    return out


def replay(rows, out):
    ng = ns = 0
    for tri in patches():
        f = factors(tri)
        a = gram(next(rows), monomials(tri, 2))
        accumulate(out, a, const(A), A)
        ng += 1
        count, = next(rows)
        assert count >= 0
        basis = monomials(tri, 1)
        for _ in range(count):
            j, *v = next(rows)
            assert 0 <= j < len(f)
            accumulate(out, gram(v, basis), f[j], A)
            ng += 1
        row = next(rows)
        assert len(row) % 3 == 0
        for k in range(0, len(row), 3):
            i, j, z = row[k:k+3]
            assert z > 0 and 0 <= i < len(f) and -1 <= j < len(f)
            accumulate(out, f[i], f[j] if j >= 0 else const(A), z)
            ns += 1
    assert next(rows, None) is None
    print("positive Gram matrices", ng, "nonnegative scalar terms", ns)
    assert (ng, ns) == (2673, 28888)


def project(poly):
    out = defaultdict(int)
    for m, v in poly.items():
        rev = tuple(sorted(2*(119-i//2)+i % 2 for i in m))
        if rev < m:
            out[rev] += (-1)**len(m)*v
        else:
            out[m] += v
    return out


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    path = Path(__file__).with_name("j120_disk.b85")
    src = base64.b85decode(b"".join(path.read_bytes().split()))
    rows = (list(map(int, line.split())) for line in bz2.decompress(src).splitlines())
    out = score()
    replay(rows, out)
    s = project(out)
    K = s.pop(())
    M = [up(1000*max(map(abs, interval(*divmod(k, 2))))) for k in range(240)]
    B = 1000**4
    err = sum(abs(v)*1000**(4-len(m))*prod(M[k] for k in m) for m, v in s.items())
    print("residual orbits", len(s), "constant upper x 10^6", -(-K*U//TOT))
    print("error upper x 10^6", -(-err*U//(TOT*B)))
    print("score upper x 10^6", -(-(K*B+err)*U//(TOT*B)))
    assert len(s) == 11697
    assert 1000*(K*B+err) < 4055922*TOT*B


if __name__ == "__main__":
    main()
