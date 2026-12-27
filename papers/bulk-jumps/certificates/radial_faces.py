"""Integer face inequalities in RadialBudget.md and TwoArms.md. Charge -1 omits the extra term."""

from itertools import product
from math import isqrt
from angle_budget import S, S2, chord

assert __debug__
s = isqrt(3 * S2)
top, rate, scale = 1774 * S // 1000, 1000, 1500


def fractions(a, b, p, q):
    return (a * S // (q if a >= 0 else p), -((-b * S) // (q if b <= 0 else p)))


def scaled(a, b, p, q):
    return min(a * p, a * q, b * p, b * q), max(a * p, a * q, b * p, b * q)


def derv(lo, hi, sig, charge, long):
    # Partial derivatives of the fee plus signed angle residual, scaled by 1000 S.
    t = [x * x for x in lo]
    T = [x * x for x in hi]
    h = isqrt(min(4 * i * j - (i + j - k) ** 2 for i, j, k in product(*zip(t, T))))
    H = isqrt(4 * T[0] * T[1] - max(0, t[0] + t[1] - T[2], t[2] - T[0] - T[1]) ** 2) + 1
    ds = []
    for j, (l, r) in enumerate(zip(lo, hi)):
        x, y = (j + 1) % 3, (j + 2) % 3
        ls, rs = scaled(s * l, (s + 1) * r, t[x] + t[y] - T[j], T[x] + T[y] - t[j])
        a, b = fractions(ls, rs, 2 * h * S2, 2 * H * S2)
        if j == 0:
            u, v = fractions(2 * l * S, 2 * r * S, h, H)
        else:
            u, v = fractions(
                (t[3 - j] - T[0] - T[j]) * S, (T[3 - j] - t[0] - t[j]) * S, l * h, r * H
            )
        f, g = scaled(sig, sig, u, v)
        co = (-2 if j == 0 else 1) * sig + (1160 if charge == j else 0)
        z, Z = fractions(
            co * S, co * S, isqrt(4 * S2 - r * r), isqrt(4 * S2 - l * l) + 1
        )
        K = (rate * long[j] - 827 * (charge == j)) * S
        ds.append((a * 1000 + f + z + K, b * 1000 + g + Z + K))
    return ds


def blow(c):
    t = max(0, (s * c - (isqrt(4 * S2 - c * c) + 1) * S) // (4 * S))
    # twice asin(t) through power 11
    u = t * t // S
    r = 0
    z = t
    for m, n in ((1, 1), (1, 6), (3, 40), (5, 112), (35, 1152), (63, 2816)):
        r += z * m // n
        z = z * u // S
    return 2 * r


def check(lo, hi, sig, charge, long):
    ds = derv(lo, hi, sig, charge, long)
    # At a zero corner, certify monotonicity pointing away from it.
    # A long coordinate has the interval [s/S,top/S] with s=floor(sqrt(3)*S).
    for i in (-1, 0, 1, 2):
        # i=-1 represents (1,1,1), i>=0 the corner with sqrt(3) at i.
        if i >= 0 and i == charge:
            continue

        def outward(j):
            if j != i:
                return not long[j] and lo[j] == S and ds[j][0] > 0
            if long[j]:
                return lo[j] == s and ds[j][0] > 0
            return hi[j] == s + 1 and ds[j][1] < 0

        if all(outward(j) for j in range(3)):
            return 1
    sample = []
    delta = 0
    for j, (l, r) in enumerate(zip(lo, hi)):
        m = (l + r) // 2 if ds[j][0] < 0 < ds[j][1] else l if ds[j][0] >= 0 else r
        sample.append(m)
        delta += min(0, ds[j][0] * (r - m), ds[j][1] * (l - m))
    a, b, c = sample
    h = 4 * a * a * b * b - (a * a + b * b - c * c) ** 2
    val = 250 * (isqrt(3 * h) // S - 3 * S) + rate * sum(
        t - s - 1 for t, j in zip(sample, long) if j
    )
    if charge >= 0:
        val += 580 * blow(sample[charge]) - 827 * (sample[charge] - S)
    val += delta // S
    if val <= 0:
        return 0
    ch = chord(b, c, a)
    if scale * ch < val:
        return 2
    if 10 * ch <= 7 * S and (val - 1160 * ch) * S2 > 55 * ch**3:
        return 2
    return 0


def search(sig, charge):
    counts = [0, 0, 0]
    depth = 0
    for long in product((0, 1), repeat=3):
        todo = [
            (
                tuple(s if j else S for j in long),
                tuple(top if j else s + 1 for j in long),
                0,
            )
        ]
        while todo:
            lo, hi, d = todo.pop()
            depth = max(depth, d)
            result = check(lo, hi, sig, charge, long)
            counts[result] += 1
            if result:
                continue
            assert d <= 82, (sig, charge, lo, hi, long)
            j = max(range(3), key=lambda i: hi[i] - lo[i])
            u = (lo[j] + hi[j]) // 2
            assert lo[j] < u < hi[j]
            todo.append((lo, hi[:j] + (u,) + hi[j + 1 :], d + 1))
            todo.append((lo[:j] + (u,) + lo[j + 1 :], hi, d + 1))
    print("done", sig, charge, counts, depth, flush=True)


if __name__ == "__main__":
    for n, rate, scale in ((1774, 1000, 1500), (1819, 1160, 1650)):
        top = n * S // 1000
        print("length limit and fee (thousandths)", n, rate)
        for j in (-1, 0, 2):
            for sig in (-1160, 1160):
                search(sig, j)
