"""Ring inequality with no restriction on the displacement vectors.

Exact integer interval arithmetic. Run from this directory with python3.
"""

from math import isqrt

assert __debug__
S = 10**6


def run(case):
    if case == 0:
        u, v, A, J, K, M, H, E = 7, 907, 130, 194, 820, 1480, 1733, 0
    else:
        u, v, A, J, K, M, H, E = 511, 703, 4, 172, 825, 1105, 2100, 40
    # x in [-u/1000,1]. For each interval use its lower endpoints for
    # linear terms and the upper endpoint of sqrt(3-3x^2) in front of -R.
    B = 500 + J
    low = 10**20
    n = 0

    def test(l, h):
        nonlocal n, low
        n += 1
        yh = isqrt(3 * (S * S - max(l, 0, -h) ** 2)) + 1
        # Check the radial derivative. Its scale is 10^6 S^2.
        b = 3 * S * S - 4 * max(h * h, l * l)
        Z = (
            1000 * M * S * S
            + 1000 * (500 + 2 * A) * l * S
            + 500 * (1000 if b >= 0 else H) * b
            - B * (max(0, h + yh) * v * S + max(0, yh - l) * (1000 * h + u * S))
        )
        if Z <= 0:
            return False
        # x=1 is the only allowed zero of the constant term.
        # Scale R,P by S and the score by 2000 S^2.
        H0 = (750 - A - B) * S + B * l
        H1 = (750 - A - B) * S + B * h
        c0 = 2 * E * S * S + 2 * min(
            (S - i) * (1000 * i + (500 - 2 * A) * S) for i in (l, h)
        )
        U = u * S // 1000 + l
        W = u * S // 1000 + h
        V = v * S // 1000
        # P=p+tR, p in [i,j], R in [a,b], negative charge (y P+z R)*K/2.
        lines = [
            (1, 0, 0, 0, W, 0, 0),
            (-1, 0, 0, 0, V, -2, 0),
            (0, U, W, 0, W, 0, 0),
            (0, -V, -V, 0, V, -2, 0),
            (-1, 2 * U, 2 * W, U, W + V, -1, 1),
            (1, -2 * V, -2 * V, V, V + W, -1, 1),
        ]
        for t, i, j, a, b, y, z in lines:
            q = J * (3 - t * t)
            r = (
                -2 * B * yh
                + min(2 * H0 * t, 2 * H1 * t)
                + min(-2 * J * t * i, -2 * J * t * j)
                + K * S * (t * y + z)
            )
            c = c0 + min(
                (2 * d + K * y * S) * p - J * p * p for d in (H0, H1) for p in (i, j)
            )
            if r + 2 * q * a >= 0:
                w = q * a * a + r * a + c
            elif r + 2 * q * b <= 0:
                w = q * b * b + r * b + c
            else:
                w = c - r * r // (4 * q) - 1
            if w <= 0 and not (
                case == 0 and h == S and i == j == 0 and a == 0 and r > 0 and c == 0
            ):
                return False
        low = min(low, Z)
        return True

    todo = [(-u * S // 1000, S, 0)]
    dep = 0
    while todo:
        l, h, d = todo.pop()
        dep = max(dep, d)
        if test(l, h):
            continue
        m = (l + h) // 2
        assert l < m < h, (l, h, case)
        todo += [(l, m, d + 1), (m, h, d + 1)]
    print(case, n, dep, low)


if __name__ == "__main__":
    run(0)
    run(1)
