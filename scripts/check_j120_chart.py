"""Energy replay for a triangular disk of 120 unit-separated points.
Run with python3 -S -B scripts/check_j120_chart.py from the repository root.
The data contain Gram entries and nonnegative multipliers, no optimizer.
"""
import base64
import bz2
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path

from check_j120_moments import LABELS, patches, monomials
from check_j120_disk import (up, iscale, const, plus, times, minus, accumulate,
                             multiply, dot, wall, gram, project)

U = 10**6
L = F(9519696, U)
R, RW = F(66, 100), F(66, 100)
h = F(12, 25)
d, dw = 2*R, 2*RW
A = U**3*209**2*h.numerator
D = 10**9
TOT = A*A*D
P = [(L*i/19, L*j/11)
     for i, j in LABELS]


def coeffs():
    # Check both endpoints of each squared side length via the four
    # unordered corners of the box and check all angular coefficients.
    alpha = F(866025, U)
    assert 4*alpha**2 < 3
    c, f, g, b, w = (F(x, U) for x in
                     (169241, 861627, -149484, 757575, 431034))
    fw = f
    assert 1 <= dw <= d and 1 < d*d < 2
    assert c > 0 and f > 0 and g < 0 and fw > 0
    assert f*f >= d*d-1 and g*g*(d*d-1) <= (d*d/2-1)**2
    assert fw*fw >= dw*dw-1 and 0 < b*dw <= 1 and 0 < w*(d+1) <= 1
    for k in range(4):
        x, y, z = [1]*(3-k)+[d*d]*k
        assert 2*(x*y+x*z+y*z)-x*x-y*y-z*z >= 4*(alpha+c*(x+y+z-3))**2
    return alpha, c, f, g, b, w, fw


def coord(i, k):
    return {(): P[i][k], (2*i+k,): h}


def interval(i, k):
    m, n = (i % 10, 9) if k == 0 else (i//10, 11)
    return (max(0, L-RW-(n-m)*d)-P[i][k])/h, (min(L, RW+m*d)-P[i][k])/h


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


def energy():
    out = defaultdict(int)
    n = 0
    for (i, (a, b)), (j, (u, v)) in combinations(enumerate(LABELS), 2):
        if abs(a-u) != 1 or abs(b-v) != 1:
            continue
        n += 1
        for k in (0, 1):
            x, y = 2*i+k, 2*j+k
            z = iscale(h*h, TOT)
            out[x, x] += z
            out[x, y] -= 2*z
            out[y, y] += z
    assert n == 209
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


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    path = Path(__file__).with_name("j120_chart.b85")
    src = base64.b85decode(b"".join(path.read_bytes().split()))
    rows = (list(map(int, line.split())) for line in bz2.decompress(src).splitlines())
    out = energy()
    replay(rows, out)
    s = project(out)
    K = s.pop(())
    M = [up(1000*max(map(abs, interval(*divmod(k, 2))))) for k in range(240)]
    B = 1000**4
    err = sum(abs(v)*1000**(4-len(m))*prod(M[k] for k in m) for m, v in s.items())
    print("residual orbits", len(s), "constant upper x 10^6", -(-K*U//TOT))
    print("error upper x 10^6", -(-err*U//(TOT*B)))
    print("energy upper x 10^6", -(-(K*B+err)*U//(TOT*B)))
    assert len(s) == 11697
    assert (K*B+err)*1000 < 302*TOT*B
    # The reflection path gives |u| <= (energy+418*s)*L/ell.
    L2 = F(209**2, 482)
    s0 = (1-L2/L**2)/2
    assert 0 < s0 < F(721, 10**9)
    assert (F(302, 1000)+418*s0)**2*L**2 < h*h*L2
    result = K+sum(map(abs, s.values()))
    print("second energy upper x 10^6", -(-result*U//TOT))
    assert 1000*result < 241*TOT
    assert F(241, 1000)+418*s0 < F(1, 4)
    assert (1-F(2, 10**7))*L**2 > L2


if __name__ == "__main__":
    main()
