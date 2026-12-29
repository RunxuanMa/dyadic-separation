"""Exact finite checks for ReversePaths and ReverseHeights. No optimal-packing test."""
from fractions import Fraction as F
from itertools import combinations, product


def directed():
    # c=(b/a)*dw, with b/a=0, +1 or -1. These values need not
    # come from one physical drawing. Compare all paths with all u.
    steps = list(combinations(range(4), 2))
    count = successful = 0
    radii = [(1, 0, 1, 1), (1, 1, 1, 1), (0, 1, 0, 0)]
    for cols in product([None, -1, 0, 1], repeat=len(steps)):
        edges = [(i, j, c) for (i, j), c in zip(steps, cols) if c is not None]
        paths = [(i, i, 0) for i in range(4)]
        for u, v, d in paths:  # also visit appended items
            for i, j, c in edges:
                if v == i:
                    paths.append((u, j, d + c))
        for rx in radii:
            for h in (-1, 0, 1):
                # Last site is on the right, first is on the left.
                top = [0, *rx[1:]]
                bot = [-r for r in rx]
                bot[-1] = max(bot[-1], h)
                by_paths = all(c <= top[i] - bot[j] for i, j, c in paths)
                values = product(*(range(-r, r + 1) for r in rx))
                by_points = any(x[0] <= 0 and x[3] >= h and
                                all(x[j] - x[i] <= -c for i, j, c in edges)
                                for x in values)
                assert by_paths == by_points
                count += 1
                successful += by_paths
    assert 0 < successful < count
    return count, successful


def undirected():
    # Costs include zero, which corresponds to a vertical unit difference.
    # Integer data suffice because the distance extension is integral here.
    steps = list(combinations(range(4), 2))
    count = successful = 0
    for arr in product([None, 0, 3, 5], repeat=len(steps)):
        edges = [(i, j, c) for (i, j), c in zip(steps, arr) if c is not None]
        dist = [[0 if i == j else 100 for j in range(4)] for i in range(4)]
        for i, j, c in edges:
            dist[i][j] = dist[j][i] = c
        for k in range(4):
            for i, j in product(range(4), repeat=2):
                dist[i][j] = min(dist[i][j], dist[i][k] + dist[k][j])
        for p, r in [((1, 2, 5, 7), (1, 1, 1, 1)), ((0, 4, 1, 5), (0, 1, 2, 2)),
                     ((0, 2, 2, 8), (1, 1, 1, 0)), ((1, 2, 2, 7), (0, 2, 2, 1))]:
            upper = [a + b for a, b in zip(p, r)]
            lower = [a - b for a, b in zip(p, r)]
            upper[0] = min(upper[0], 0)
            lower[-1] = max(lower[-1], 7)
            by_path = all(lower[j] <= upper[i] + dist[i][j]
                          for i, j in product(range(4), repeat=2))
            values = product(*(range(a, b + 1) for a, b in zip(lower, upper)))
            by_points = any(x[0] <= 0 and x[3] >= 7 and
                            all(abs(x[i] - x[j]) <= c for i, j, c in edges)
                            for x in values)
            assert by_points == by_path
            count += 1
            successful += by_path
    assert 0 < successful < count
    return count, successful


def labelled():
    # 3+2 triangular patch. Remove edges independently to test all subgraphs.
    pts = [(0, 0), (1, 1), (2, 0), (3, 1), (4, 0)]
    edges = [(i, j, abs(pts[i][1] - pts[j][1]))
             for i, j in combinations(range(len(pts)), 2)
             if (pts[j][0] - pts[i][0])**2 + 3 * (pts[j][1] - pts[i][1])**2 == 4]
    g, E = F(1, 64), F(32, 25)
    G = g * F(11, 10)
    sigma = g * g * E / 2
    assert (1 - sigma)**2 + G**2 < 1
    assert (F(1, 2) + sigma)**2 + F(3, 4) - 2 * F(86, 100) * G + G**2 < 1
    cases = accepted = failures = 0
    for mask in range(1 << len(edges)):
        steps = [e for k, e in enumerate(edges) if mask & (1 << k)]
        for h in product(range(2), repeat=len(pts)):
            if any(slant and (h[i] - h[j]) * (pts[i][1] - pts[j][1]) > 0
                   for i, j, slant in steps):
                continue
            # Implement the path test by marking after the first switch.
            mark = [0] * len(pts)
            for i, j, slant in steps:
                if slant and h[i] != h[j]:
                    continue
                mark[j] = max(mark[j], mark[i] + abs(h[i] - h[j]))
            cases += 1
            if max(mark) > 1:
                failures += 1
                continue
            # Check the actual squared upper distances (sqrt(3)/2 > .86).
            for i, j, slant in steps:
                dx = F(pts[j][0] - pts[i][0], 2) - sigma * (mark[j] - mark[i])
                jump = G * abs(h[i] - h[j])
                dy_sq = jump**2 + slant * (F(3, 4) - 2 * F(86, 100) * jump)
                assert dx**2 + dy_sq <= 1
            accepted += 1
    assert accepted > 0 and failures > 0
    return cases, accepted, failures


def powers():
    # Endpoint checks use the affine upper estimate in the proof.
    for delta, scale, E in product(range(1, 1001), [100, 200, 3000],
                                   (F(32, 25), F(131, 100))):
        d = F(delta, 1000)
        g = F(1, scale)
        if d >= 20 * g**2:
            assert (1 + 4*g**2) * (1 + d/8)**2 * (E-d) <= E
    assert F(37, 32) < F(7, 6) - F(3, 600)


if __name__ == "__main__":
    print("directed total, feasible", directed())
    print("undirected total, feasible", undirected())
    print("labelled total, pass, fail", labelled())
    powers()
    print("powers passed")
