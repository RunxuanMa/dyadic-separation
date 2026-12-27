"""Integer interval certificates for Capped.md and Shared.md.

The basic interval operations, the Heron bounds, and the arctangent
series are the ones in hinge_faces.py. All constants are rationals.
"""

from itertools import product
from hinge_faces import I, S, s, D, eta, angleB, atan, height, one, lm0

assert __debug__


def capped(lo, hi, n):
    z = tuple(I(x, y) for x, y in zip(lo, hi))
    a, b, c = z
    h = height(a, b, c)
    if h is None or h.r < (a * b * c).l:
        return 1
    if h.l < S // 2:
        return 0
    # F=E+sign eta R_i minus a multiple of H-abc
    base = n == 1 and lo == (s.l, S, S)
    q = [x * x for x in z]
    dB = [I(0) if j < n else 2 / (4 - y).root() for j, y in enumerate(q)]
    dH = [2 * x * (q[j - 1] + q[j - 2] - q[j]) / h for j, x in enumerate(z)]
    phi = {}
    for i in range(3):
        for sign in [1, -1]:
            mu = I(0)
            if n == 1:
                if i == 0 and sign == -1:
                    mu = 5 * one / 4
                if i != 0 and sign == 1:
                    mu = 3 * one / 4

            def deriv(j):
                da = (
                    2 * z[i] / h
                    if i == j
                    else (q[3 - i - j] - q[i] - q[j]) / (z[j] * h)
                )
                return (
                    s * dH[j] / 4
                    + sign * eta * (da + (-2 if i == j else 1) * dB[j] / 2)
                    - mu * (dH[j] - z[j - 1] * z[j - 2])
                )

            dp = tuple(deriv(j) for j in range(3))
            if base and all(d.l > 0 for d in dp):
                continue
            mid = tuple(
                l if d.l >= 0 else r if d.r <= 0 else (l + r) // 2
                for l, r, d in zip(lo, hi, dp)
            )
            if mid not in phi:
                zz = tuple(I(x) for x in mid)
                H = height(*zz)
                BB = [D if j < n else angleB(x) for j, x in enumerate(zz)]
                EE = (s * H - 3) / 4
                G = H - zz[0] * zz[1] * zz[2]
                phi[mid] = (zz, H, BB, EE, G)
            zz, H, BB, EE, G = phi[mid]
            X, Y, Z = zz[i], zz[i - 1], zz[i - 2]
            rm = (Y + Z) * (Y + Z) - X * X
            if rm.l <= 0 or H.r > 2 * rm.l:
                return 0
            angle = 2 * atan(H / rm)
            val = (
                EE
                + sign * eta * (angle - D - BB[i] + (BB[i - 1] + BB[i - 2]) / 2)
                - mu * G
            )
            loss = sum(
                min(0, d.l * (r - m), d.r * (l - m))
                for l, r, m, d in zip(lo, hi, mid, dp)
            )
            if val.l * S + loss <= 0:
                return 0
    return 2


def cotangent(lo, hi, active):
    z = tuple(I(x, y) for x, y in zip(lo, hi))
    l, a, b = z
    h = height(l, a, b)
    if h is None or h.r < (l * a * b).l:
        return 1
    if h.l < S // 2:
        return 0
    q = [x * x for x in z]
    dB = [I(0) if act else 2 / (4 - y).root() for act, y in zip((True,) + active, q)]
    dH = [2 * x * (q[j - 1] + q[j - 2] - q[j]) / h for j, x in enumerate(z)]

    def deriv(j):
        da = 2 * z[1] / h if j == 1 else (q[2 - j] - q[1] - q[j]) / (z[j] * h)
        dt = (2 * (-1 if j == 0 else 1) * z[j] - (q[1] + q[2] - q[0]) * dH[j] / h) / h
        return s * dH[j] / 4 + eta * (da + (-2 if j == 1 else 1) * dB[j] / 2) - dt / 4

    dp = tuple(deriv(j) for j in range(3))
    if hi[0] == 2 * S and lo[2] == S and dp[0].r < 0 and dp[2].l > 0:
        if (active[0] and lo[1] == s.l and dp[1].l > 0) or (
            not active[0] and hi[1] == s.r and dp[1].r < 0
        ):
            return 2
    mid = tuple(
        x if d.l >= 0 else y if d.r <= 0 else (x + y) // 2
        for x, y, d in zip(lo, hi, dp)
    )
    L, A, B = map(I, mid)
    H = height(L, A, B)
    rm = (L + B) * (L + B) - A * A
    if rm.l <= 0 or H.r > 2 * rm.l:
        return 0
    theta = 2 * atan(H / rm)
    BA = D if active[0] else angleB(A)
    BB = D if active[1] else angleB(B)
    val = (
        (s * H - 6) / 4 + eta * (theta - BA + BB / 2) - (A * A + B * B - L * L) / H / 4
    )
    loss = sum(
        min(0, d.l * (r - m), d.r * (l - m)) for l, r, m, d in zip(lo, hi, mid, dp)
    )
    return 3 if val.l * S + loss > 0 else 0


def shared(lo, hi, unused):
    c, d, l = (I(x, y) for x, y in zip(lo, hi))
    h = height(c, d, l)
    if h.l <= 0:
        return 0
    rm = 2 * d * l + d * d + l * l - c * c
    if rm.l <= 0 or h.r > 2 * rm.l:
        return 0
    u = h / rm
    C = 2 * I(atan(I(u.l)).l, atan(I(u.r)).r)
    ld = I(
        max(0, min(lm0.l, (lm0 + (d - 2) * 145 / 100).l)),
        max(0, min(lm0.r, (lm0 + (d - 2) * 145 / 100).r)),
    )
    # G is at least the altitude divided by sqrt(3).
    y = 1 - 4 / (d * d)
    lower = I(max(0, y.l)).root() / s
    K = (
        (s * h - 3) / 4
        + eta * (C - D / 2 + angleB(l) / 2)
        - ld * D / 2
        + ld * lower
        - 149 * (c - 1) / 100
    )
    return int(K.l > 4 * S // 100)


def certify(check, key, lo, hi):
    st = [(lo, hi, 0)]
    count = [0, 0, 0, 0]
    depth = 0
    while st:
        lo, hi, d = st.pop()
        depth = max(d, depth)
        k = check(lo, hi, key)
        count[k] += 1
        if k:
            continue
        assert d < 100, (lo, hi, key)
        t = max(range(3), key=lambda j: hi[j] - lo[j])
        m = (lo[t] + hi[t]) // 2
        assert lo[t] < m < hi[t]
        st.append((lo[:t] + (m,) + lo[t + 1 :], hi, d + 1))
        st.append((lo, hi[:t] + (m,) + hi[t + 1 :], d + 1))
    print(check.__name__, key, sum(count), depth, flush=True)


def vertices():
    # Radial endpoint allowance by a tangent at 1.42 and derivative at 1.43.
    def deriv(n):
        return 827 * one / 1000 - eta / (4 - (n * one / 100) * (n * one / 100)).root()

    assert 0 < deriv(142).l < deriv(142).r < 4 * S // 1000
    assert deriv(143).r < 0
    assert (
        827 * 42 * one / 100000 - eta * angleB(142 * one / 100) / 2
    ).r < 39 * S // 1000
    for c, d in product((s, 2 * one, 21 * one / 10), repeat=2):
        h = height(c, d, one)
        angle = 2 * atan(h / ((c + d) * (c + d) - 1))
        lm = (lm0 if c.l >= 2 * S else I(0)) + (lm0 if d.l >= 2 * S else I(0))
        f = (s * h - 3) / 4 - eta * angle - lm * D / 2
        if sorted([c.l, d.l]) == [s.l, 2 * S]:
            assert f.l <= 0 <= f.r  # Exact equality proved in the text.
        else:
            assert f.l > 6 * S // 1000


if __name__ == "__main__":
    for n in range(1, 4):
        certify(capped, n, (s.l,) * n + (S,) * (3 - n), (2 * S,) * n + (s.r,) * (3 - n))
    for flags in product((False, True), repeat=2):
        lo = (S,) + tuple(s.l if a else S for a in flags)
        hi = (2 * S,) + tuple(2 * S if a else s.r for a in flags)
        certify(cotangent, flags, lo, hi)
    certify(shared, None, (s.l, s.l, S), (21 * S // 10, 21 * S // 10, s.r))
    vertices()
