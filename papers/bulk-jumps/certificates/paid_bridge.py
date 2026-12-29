"""Finite integer checks for PaidBridge, MovableRays and TurnPrice.

Space (i,w) is in half steps.  An upward step changes w by 1
and i by plus or minus 1. No floating point tests.
"""
from itertools import product
from math import isqrt


def ray_checks():
    count = 0
    parities = set()
    R, D, rho = 22, 7, 1
    for A, B in product(range(R, R + 3), repeat=2):
        if (A + B) % 2:
            continue
        for X in range(-1, 3 * R):
            for Y in range(-1, 3 * R):
                if (A + B + Y - X) % 4 or abs(X - Y) >= A + B:
                    continue
                Z, T = A + X - R, B + Y - R
                if min(Z, T) <= 0:
                    continue
                for l in range(0, A - D - rho, 2):
                    z = Z - 2 * l
                    if z <= max(0, Y - B - R):
                        continue
                    for r in range(0, B - D - rho, 2):
                        t = T - 2 * r
                        if t <= max(0, X - A - R):
                            continue
                        # Recover the path from the four signed lengths.
                        negative = (A + B + Y - X) // 2
                        u, v = negative - r, A + B - negative - l
                        assert min(u, v) > 0 and not (u % 2 or v % 2)
                        i, w = -X + l, -A + l
                        assert -i - w == R + z and w < -D - rho
                        assert -2 * (w + D) == A + R - 2 * D - X + z
                        i -= u
                        w += u
                        assert (2 * i, 2 * w) == (-2 * R - z - t, t - z)
                        assert i + abs(w) < -R
                        i += v
                        w += v
                        assert -i + w == R + t and w > D + rho
                        assert 2 * (w - D) == B + R - 2 * D - Y + t
                        assert (i - r, w + r) == (-Y, B)
                        parities.add(((X + A) % 2, z % 4, t % 4,
                                      l == 0, r == 0))
                        count += 1
    assert len(parities) == 32
    return count, len(parities)


def wall_checks():
    # Two turns are needed if reflection reverses the useful sign.
    R, D, rho = 64, 20, 1
    sizes = [0, 0]
    for A, B in product(range(R, R + 2), repeat=2):
        if (A + B) % 2:
            continue
        for shift in range(A + B):
            if (A + B - shift) % 4:
                continue
            sw = int(shift > R)
            if not sw:
                length = (A + B + shift) // 2
                turns = [(-u, length - u) for u in range(D + rho + 1, A)
                         if abs(2 * u - length) <= 2 * rho and (A - u) % 2 == 0]
            else:
                length = (A + B - shift) // 2
                turns = [(u, u + length) for u in range(D + 2 * rho, D + 3 * rho + 1)
                         if (A + u) % 2 == 0]
            assert turns and length % 2 == 0
            for t, s in turns:
                assert -A < t < s < B and min(abs(t), abs(s)) > D + rho
                assert (B - s) % 2 == 0
                delta = (A + t) - length + B - s
                assert (delta if sw else -delta) == shift
                sizes[sw] += 1
    return sizes


def patch_program(N, a, d, phase, delay):
    """Check all surviving bottom-to-top paths by exact dynamic programming."""
    q = 4 * d
    p = 3 * q
    R, A = p + q, p + q + delay
    l = d - a
    assert N * l <= d
    # x2 = twice the tangential coordinate. Its step on one line is 4.
    top = d - ((d - phase) % 2)
    first = -(N - 1) * l
    first += (top - first + 2) % 4 - 2
    centers = [first + 2 * i * l for i in range(N)]

    def patch(i, w):
        z = -i - w - R
        if not -d <= z <= top:
            return False
        x2 = 4 * (w + q) + z
        return any(abs(x2 - c) <= top - z for c in centers)

    def hole(i, w):
        if abs(w) < q and abs(i) < p:
            return True
        z = -i - w - R
        return -2 * d <= z <= -d // 2 and abs(4 * (w + q) + z) <= 6 * d

    # Check closure on every interior slant and horizontal step locally.
    patches = 0
    for w in range(-q - 2 * d, -q + 2 * d):
        for i in range(-p - 4 * d, -p + 4 * d):
            if (i + w) % 2 != phase or not patch(i, w) or hole(i, w):
                continue
            assert (hole(i + 2, w) or patch(i + 2, w))
            assert (hole(i + 1, w + 1) or patch(i + 1, w + 1))
            patches += 1
    assert patches
    margin = 5
    # Source is arbitrary inside the permitted column band.
    table = {-X: 0 for X in range(1, d - margin + 1) if (X + A) % 2 == phase}
    for w in range(-A, A):
        nxt = {}
        for i, cost in table.items():
            z = -i - w - R
            if a and z < a + margin - delay:
                continue  # z cannot increase
            for step in (-1, 1):
                ii = i + step
                if abs(w + 1) < q and ii >= 0:
                    continue  # paths on the chosen side
                if hole(ii, w + 1):
                    continue
                cross = patch(i, w) != patch(ii, w + 1)
                if cross and step == 1:
                    continue
                nxt[ii] = min(nxt.get(ii, 10**6), cost + int(cross))
        table = nxt
    costs = [cost for i, cost in table.items()
             if i < 0 and (not a or -i >= 2 * R + a + margin)]
    assert costs and min(costs) == 2 * N, (N, a, d, phase, delay, costs[:5])
    return patches, len(costs)


def fee_checks():
    # Integer units H=1. Use the sharp packing law qH+sqrt(k-qH^2).
    # Check subadditivity with exact squared radicals, including both
    # sides of each change of branch.
    count = 0
    for H in range(1, 18):
        square = H * H
        for a in range(square):
            for b in range(square):
                if a + b >= square:
                    r = a + b - square
                    # sqrt a + sqrt b >= H + sqrt r
                    assert a * b >= square * r
                else:
                    assert a * b >= 0
                count += 1
    for q in range(1, 101):
        for x in range(q + 1):
            for H in range(1, 26):
                # Upper and lower bounds with a common rational mesh.
                scale = 10**9

                def price(n):
                    a, b = divmod(n, H * H)
                    return a * H * scale + isqrt(b * scale * scale)

                left = price(q) + 1 - price(q - x) if x else 0
                assert left**2 * q <= 4 * x * price(q)**2
    return count


if __name__ == "__main__":
    print("four segments, parity types", ray_checks())
    print("two wall turns", wall_checks())
    programs, points, ends = 0, 0, 0
    for n, a, w in ((1, 0, 14), (1, 5, 14), (2, 14, 14), (3, 30, 14),
                    (4, 42, 14), (6, 80, 16)):
        for phase, delay in product((0, 1), (-1, 0, 1)):
            p, e = patch_program(n, a, a + w, phase, delay)
            programs += 1
            points += p
            ends += e
    print("patch programs, points, exits", programs, points, ends)
    print("radical comparisons", fee_checks())
