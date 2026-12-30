"""Integer score replay with an independent reflection between each pair of rows.

Use only the standard library, with assertions enabled. All data are
Gram entries, nonnegative coefficients and signed row corrections.
"""

import base64
import bz2
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import lcm, prod
from pathlib import Path

from check_j120_disk import (
    accumulate,
    const,
    dot,
    gram,
    iscale,
    minus,
    monomials,
    multiply,
    patches,
    plus,
    times,
    up,
)

U = 10**6
L = F(9643434, U)
R, RW = F(72, 100), F(63, 100)
d, dw = 2 * R, 2 * RW
h = F(13, 20)
A = lcm(U**3, h.numerator)
D = 10**9
TOT = A * A * D
P = [
    (L / 2 + F(2 * i - 9, 2), L / 2 + F(433 * (2 * j - 11), 1000))
    for j in range(12)
    for i in range(10)
]


def coeffs():
    # Check both endpoints of each squared side length via the four
    # unordered corners of the box and check all angular coefficients.
    alpha = F(866025, U)
    assert 4 * alpha**2 < 3
    c, f, g, b, w, fw = (
        F(x, U) for x in (124159, 1036147, 35517, 793650, 409836, 766551)
    )
    assert 1 <= dw <= d and 2 <= d * d < 3
    assert c > 0 and f > 0 and g >= 0 and fw > 0
    assert f * f >= d * d - 1 and g * g * (d * d - 1) >= (d * d / 2 - 1) ** 2
    assert fw * fw >= dw * dw - 1 and 0 < b * dw <= 1 and 0 < w * (d + 1) <= 1
    for k in range(4):
        x, y, z = [1] * (3 - k) + [d * d] * k
        assert (
            2 * (x * y + x * z + y * z) - x * x - y * y - z * z
            >= 4 * (alpha + c * (x + y + z - 3)) ** 2
        )
    return alpha, c, f, g, b, w, fw


def coord(i, k):
    return {(): P[i][k], (2 * i + k,): h}


def interval(i, k):
    m, n = (i % 10, 9) if k == 0 else (i // 10, 11)
    return (max(0, L - RW - (n - m) * d) - P[i][k]) / h, (
        min(L, RW + m * d) - P[i][k]
    ) / h


def wall(i, j):
    if i // 10 == j // 10 and i // 10 in (0, 11):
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
            out.extend([{(): -lo, (2 * i + k,): 1}, {(): hi, (2 * i + k,): -1}])
    edges = []
    lengths = []
    for i, j in combinations(tri, 2):
        side = wall(i, j)
        v = [minus(coord(j, k), coord(i, k)) for k in range(2)]
        edges.append(v)
        u = dot(v, v)
        lengths.append(u)
        r = d if side is None else dw
        out.extend([minus(u, const(1)), minus(const(r * r), u)])
        if side is not None:
            y = v[1 - side]
            ab = plus(coord(i, side), coord(j, side))
            if P[i][side] > L / 2:
                ab = minus(const(2 * L), ab)
            out.extend(
                [minus(y, const(b)), minus(times(y, fw), ab), minus(times(y, dw), u)]
            )
    e1, e2, e3 = edges
    q = minus(multiply(e1[0], e2[1]), multiply(e1[1], e2[0]))
    assert q[()] != 0
    if q[()] < 0:
        q = times(q, -1)
    z = plus(*lengths, const(-3))
    out.extend(
        [
            minus(q, plus(const(alpha), times(z, c))),
            minus(times(q, d), plus(const(1), times(z, w))),
        ]
    )
    for t in (dot(e1, e2), dot(e2, e3), times(dot(e1, e3), -1)):
        out.extend([minus(times(q, f), t), plus(times(q, g), t)])
    return [{m: iscale(x, A) for m, x in pol.items()} for pol in out]


def score():
    layers = [defaultdict(int) for _ in range(11)]
    layers[0][()] = iscale((120 * 497933 - 40602038) * F(1, 10000), TOT)
    for i in range(120):
        s = [minus(coord(i, k), const(L / 2)) for k in (0, 1)]
        q = dot(s, s)
        xy = multiply(*s)
        v = minus(
            times(q, F(10383881, 10**7)),
            times(plus(multiply(q, q), times(multiply(xy, xy), 4)), F(1192616, 10**9)),
        )
        for m, x in v.items():
            layers[min(i // 10, 10)][m] += iscale(x, TOT)
    return layers


def replay(rows, layers):
    ng = ns = 0
    for tri in patches():
        out = layers[min(tri) // 10]
        f = factors(tri)
        a = gram(next(rows), monomials(tri, 2))
        accumulate(out, a, const(A), A)
        ng += 1
        (count,) = next(rows)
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
            i, j, z = row[k : k + 3]
            assert z > 0 and 0 <= i < len(f) and -1 <= j < len(f)
            accumulate(out, f[i], f[j] if j >= 0 else const(A), z)
            ns += 1

    ne = 0
    for j, *m, z in rows:
        assert 1 <= j <= 5 and 1 <= len(m) <= 4 and all(i // 20 == j for i in m)
        m = tuple(sorted(m))
        mirror = tuple(sorted(20 * j + 2 * (9 - (i % 20) // 2) + i % 2 for i in m))
        sign = (-1) ** sum(i % 2 == 0 for i in m)
        assert m < mirror or (m == mirror and sign == 1)
        for s, b in ((j, 1), (j - 1, -1)):
            layers[s][m] += b * z * A * A
            if m != mirror:
                layers[s][mirror] += b * sign * z * A * A
        ne += 1
    assert (ng, ns, ne) == (2693, 31368, 1285)
    print("Gram matrices", ng, "nonnegative scalar terms", ns, "row corrections", ne)


def project(layers):
    out = defaultdict(int)
    for s, poly in enumerate(layers):
        for m, v in poly.items():
            if not m:
                out[()] += v
                continue
            assert all(i // 20 in (s, s + 1) for i in m)
            rev = tuple(sorted(2 * (119 - i // 2) + i % 2 for i in m))
            if (10 - s, rev) < (s, m):
                out[10 - s, rev] += (-1) ** len(m) * v
            else:
                out[s, m] += v
    return out


def check_symmetries():
    # Verify the diagonals used by the imported triangle iterator.
    faces = set(patches())
    faces.update({tuple(sorted(119 - i for i in t)) for t in faces})
    assert len(faces) == 198

    def strip(s, rising):
        q = set()
        for i in range(10 * s, 10 * s + 9):
            if rising:
                q |= {(i, i + 1, i + 11), (i, i + 10, i + 11)}
            else:
                q |= {(i, i + 1, i + 10), (i + 1, i + 10, i + 11)}
        return q

    def reflect(i):
        return i + 9 - 2 * (i % 10)

    for s in range(11):
        assert strip(s, s % 2) <= faces
        assert {tuple(sorted(map(reflect, t))) for t in strip(s, 1 - s % 2)} == strip(
            s, s % 2
        )
    for i in range(120):
        for k in range(2):
            lo, hi = interval(i, k)
            a, b = interval(119 - i, k)
            assert (lo, hi) == (-b, -a)
            a, b = interval(reflect(i), k)
            assert (lo, hi) == ((-b, -a) if k == 0 else (a, b))
    assert L * 708 < 9490 * R and L * 618034 < 9490000 * RW


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_symmetries()
    path = Path(__file__).with_name("j120_ribbons.b85")
    src = base64.b85decode(b"".join(path.read_bytes().split()))
    rows = (list(map(int, line.split())) for line in bz2.decompress(src).splitlines())
    out = score()
    replay(rows, out)
    s = project(out)
    K = s.pop(())
    M = [up(1000 * max(map(abs, interval(*divmod(k, 2))))) for k in range(240)]
    B = 1000**4
    err = sum(
        abs(v) * 1000 ** (4 - len(m)) * prod(M[k] for k in m) for (_, m), v in s.items()
    )
    print("residual orbits", len(s), "constant upper x 10^6", -(-K * U // TOT))
    print("error upper x 10^6", -(-err * U // (TOT * B)))
    print("score upper x 10^6", -(-(K * B + err) * U // (TOT * B)))
    assert K * U <= 4055487138 * TOT and err * U <= 1040474 * TOT * B
    assert len(s) == 14242
    assert 1000 * (K * B + err) < 4056528 * TOT * B


if __name__ == "__main__":
    main()
