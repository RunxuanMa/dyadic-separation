"""Exact finite checks for CapTrace (6) and SameTransfer (6).

Half-step integer coordinates. They test implementation details of the
inequalities, not continuum compactness, the real optimum or the large-m limit.
"""
from fractions import Fraction as F
from itertools import product


def cap_checks():
    total = 0
    # Upper left patch. Phi has slope at most 1/3. The last direct
    # horizontal sample need not have the same parity as the boundary.
    for parity, denom, pad, group in product((0, 1), (3, 5, 11), (1, 4, 7), (2, 5)):
        height = 19
        width = (height + pad + 2) * denom
        direct, patch, u, v = set(), set(), {}, {}
        maxima = {}
        for w in range(height + 1):
            for x in range(width + 1):
                if (x + w) % 2 != parity:
                    continue
                z = x, w
                if w == height:
                    direct.add(z)
                    u[z] = 0
                    v[z] = (3 * width + x) // 3
                elif x <= denom * w:
                    direct.add(z)
                    u[z] = x
                    v[z] = 0
                elif x <= denom * (w + pad):
                    patch.add(z)
                    j = w // group
                    maxima[j] = max(maxima.get(j, 0), denom * w)
        for x, w in patch:
            u[x, w] = maxima[w // group]
        for x, w in sorted(patch, key=lambda z: -z[1]):
            z = x, w
            targets = [(x + side, w + 1) for side in (-1, 1)]
            v[z] = min([0] + [v[t] - abs(u[t] - u[z]) for t in targets if t in u])
        for z in u:
            x, w = z
            if x == 0:
                assert u[z] == 0
            if (x + 2, w) in u:
                assert u[x + 2, w] >= u[z]
            for side in (-1, 1):
                t = x + side, w + 1
                if t not in u:
                    continue
                assert not (z in direct and t in patch)
                assert v[t] - v[z] + side * (u[t] - u[z]) >= 0
                total += 1
    return total


def staircase_checks():
    total = 0
    transition = 0
    # Scale by two, so the symmetry axis may be half a step from a row.
    for parity, shift, L, q, t in product((0, 1), (0, 1), (37, 42), (12, 16), (22, 25)):
        field = {}
        for w, x in product(range(-L + 6 + shift, L - 5, 2), range(-62, 63, 2)):
            if (x // 2 + (w - shift) // 2) % 2 != parity:
                continue
            if abs(w) <= q + 2 and abs(x) <= L - q + 6:
                continue
            if abs(w) < t and abs(x) <= 6:
                continue
            j = ((w <= -q) - (w >= q)) * (abs(x) <= L - abs(w))
            a = (x >= 0) if abs(w) < t else (x >= -(L - abs(w)))
            N = (w > -t) + (w >= t)
            field[x, w] = j, a, N
        for (x, w), (j, a, N) in field.items():
            if (x + 4, w) in field:
                j2, a2, _ = field[x + 4, w]
                if a2 != a:
                    assert abs(j2 - j) == 1 and abs(w) >= t
            for sign in (-1, 1):
                z = x + 2 * sign, w + 2
                if z in field:
                    j2, a2, N2 = field[z]
                    assert j2 >= j and N2 >= N
                    if a != a2:
                        assert j2 > j or N2 > N
                        transition += (j == j2)
                    total += 1
    assert transition > 0
    return total, transition


def exponents():
    # Approach the open endpoint 1/9 from below. All tests use rationals.
    for power in range(2, 31):
        u = F(1, 10 ** power)
        theta = F(1, 9) - u
        lo, hi = 2 * theta + u / 2, 2 * theta + u
        eta = min(F(1, 100000), u / 4)
        assert 2 * theta < lo < hi < F(2, 9)
        assert 4 * hi + theta + eta < 1
        assert 3 * (eta + hi) < 1
        assert 2 * eta + 4 * hi < 2
        assert 3 * hi < 1
        assert F(484, 1000) + hi + theta < 1
        assert F(70, 100) + hi < 1
        assert F(22, 100) - F(24, 1000) > theta


if __name__ == "__main__":
    exponents()
    print("cap slants", cap_checks())
    print("staircase slants, transitions needing extra drift", staircase_checks())
