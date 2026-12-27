"""Exact point-coordinate checks for the triangle tiling of TileStrip.md.

All coordinates are in the lattice basis with Gram form x*x+x*y+y*y.
A displacement along a face normal is a rational multiple of an integer
vector. The program uses one common denominator, including for the required
strict distance gain. Only the nearest-neighbor tests need enumeration.
"""

from collections import Counter
from math import lcm


assert __debug__
BASIS_EDGES = ((1, 0), (0, 1), (-1, 1))
NORMALS = ((-1, -1), (2, -1), (-1, 2))


def d(j, c):
    return (32 + 3 * c) * 2**j - 20 - 2 * j


def norm2(x, y):
    return x * x + x * y + y * y


def single(j, color, den):
    """Return all coordinates in the triangle with a common signed dilation."""
    seen = {(0, 0): None, (1, 0): None}
    xs = den // (2 * (20 + color))
    seen[0, 1] = (xs, -2 * xs)
    for a in range(j):
        L = 2**a
        sign = (-1) ** a
        t = (1 - sign * L) // 3
        scale = den // (2 * 256 * L * 2 ** d(a, color))
        assert scale * 2 * 256 * L * 2 ** d(a, color) == den
        for u, (nx, ny) in enumerate(NORMALS):
            for i in range(1, L + 1):
                for b in range(i, L + 1):
                    v = [0] * 3
                    v[u] = -i
                    v[(u + 1) % 3] = b
                    v[(u + 2) % 3] = L + i - b
                    loc = (t + sign * v[1], t + sign * v[2])
                    assert loc not in seen
                    m = scale * (32 * L - 16 * i + 2 * b - L - i) * sign
                    seen[loc] = (m * nx, m * ny)
    L = 2**j
    sign = (-1) ** j
    t = (1 - sign * L) // 3
    ans = {
        ((x - t) * sign, (y - t) * sign): (
            None if w is None else (w[0] * sign, w[1] * sign)
        )
        for (x, y), w in seen.items()
    }
    assert set(ans) == {(x, y) for x in range(L + 1) for y in range(L + 1 - x)}
    assert sum(w is None for w in ans.values()) == 2
    return ans


def run(j):
    L = 2**j
    den = lcm(*range(20, 28)) << d(j, 7)
    # Use the actual sharper delta on the tile with smallest allowance.
    target = (den + den // 2 ** d(j, 7)) ** 2
    tiles = [single(j, c, den) for c in range(8)]
    world = {}
    for a in range(-1, 3):
        for b in range(-1, 3):
            for flip in range(2):
                color = (a % 2) * 4 + (b % 2) * 2 + flip
                for (x, y), move in tiles[color].items():
                    if flip:
                        x, y = L + 1 - x, L - y
                        if move is not None:
                            move = (-move[0], -move[1])
                    point = ((L + 2) * a + x, (L + 1) * b + y)
                    assert point not in world
                    world[point] = (a, b, flip), color, move
                    if move is not None:
                        assert 400 * norm2(*move) <= den**2
    assert len(world) == 16 * (L + 2) * (L + 1)
    count = Counter()
    for (x, y), (ta, ca, va) in world.items():
        if not (0 <= ta[0] <= 1 and 0 <= ta[1] <= 1):
            continue
        for dx, dy in BASIS_EDGES:
            tb, cb, vb = world[x + dx, y + dy]
            if ta == tb:
                if va is not None and vb is not None:
                    assert norm2(
                        den * dx + vb[0] - va[0], den * dy + vb[1] - va[1]
                    ) >= target
                    count["within"] += 1
                continue
            assert ca != cb
            for u, v in ((va, vb), (va, (0, 0)), ((0, 0), vb)):
                if u is None or v is None:
                    continue
                assert norm2(den * dx + v[0] - u[0], den * dy + v[1] - u[1]) >= target
                count["across" if any(u) and any(v) else "against fixed"] += 1
    print(f"L {L}, exponent {d(j,7)}, tests {dict(count)}", flush=True)
    return sum(count.values())


if __name__ == "__main__":
    print("total", sum(run(j) for j in range(8)))
