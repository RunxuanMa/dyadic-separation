"""Exact stress certificate and face enumeration for HollowCore.md.

This program uses only Python's standard library. Run without -O.
"""
from fractions import Fraction as F


def check_stress():
    def ok(i, j):
        return (0 <= i <= 16 and 0 <= j <= 16 and (i, j) != (16, 16)
                and not (8 <= i <= 9 and 8 <= j <= 9))

    sites = [(i, j) for i in range(17) for j in range(17) if ok(i, j)]
    edges = [(i, j) for i, j in sites if ok(i+1, j)]
    index = {edge: 2*i for i, edge in enumerate(edges)}
    equations = []
    positive = []

    # A term (edge, x, y) is a multiple (x + y sqrt(3)) of h[edge].
    def h(i, j, x=1, y=0):
        return [((i, j), x, y)] if (i, j) in index else []

    def z(i, j):
        e = (-1)**j
        return h(i, j, e) + h(i-1, j, -e) + h(j-1, i, 2, -1) + h(j, i, 2, -1)

    def equal(u, v):
        equations.append((u + [(e, -x, -y) for e, x, y in v], 0))

    for i, j in sites:
        a, b = i - (-1)**j, j - (-1)**i
        if ok(a, b):
            equal(z(i, j), z(a, b))
            equal(z(i, j), z(j, i))
            positive.append(z(i, j))
        elif i == 16*(j % 2):
            positive.append(z(i, j))
        else:
            equal(z(i, j), [])

    for i, j in edges:
        positive.append(h(i, j))
        for t in [3, 11]:
            if i in (t-1, t):
                equal(h(i, j), h(i+2, j))
            if j == t:
                equal(h(i, j), h(i, j+2))

    for i, j, n in [(6, 16, 16), (5, 6, 30), (6, 14, 27), (1, 0, 26), (9, 0, 13),
                    (8, 2, 6), (4, 10, 4), (1, 1, 12), (0, 6, 33), (12, 6, 19),
                    (0, 2, 2), (7, 7, 24), (0, 8, 19), (13, 14, 21)]:
        equations.append((h(i, j), n))

    # Eliminate rational coordinates. The last column is the right side.
    pivots = {}
    size = 2 * len(edges)

    def add(row):
        while row:
            j = min(row)
            a = row.pop(j)
            if not a:
                continue
            if j not in pivots:
                pivots[j] = {k: v/a for k, v in row.items() if v}
                return
            for k, v in pivots[j].items():
                row[k] = row.get(k, 0) - a*v

    for terms, n in equations:
        for r in [0, 1]:
            row = {size: F(n*(1-r))}
            for e, x, y in terms:
                i = index[e]
                for j, a in [(i+r, x), (i+1-r, y*(3-2*r))]:
                    row[j] = row.get(j, F(0)) + a
            add(row)
    assert set(pivots) == set(range(size))
    w = [F(0)] * size
    for i in reversed(range(size)):
        w[i] = sum(a * (1 if j == size else -w[j]) for j, a in pivots[i].items())

    # Substitute in the original equations, independently of elimination.
    def value(terms):
        u = v = 0
        for e, x, y in terms:
            i = index[e]
            u += x*w[i] + 3*y*w[i+1]
            v += y*w[i] + x*w[i+1]
        return u, v

    for terms, n in equations:
        assert value(terms) == (n, 0)
    for terms in positive:
        u, v = value(terms)
        u -= F(2, 5)
        assert (u >= 0 and v >= 0 and u+v > 0 or
                u > 0 and u*u > 3*v*v or v > 0 and 3*v*v > u*u)
    assert (len(sites), len(edges), len(equations), len(positive)) == (284, 265, 629, 530)
    print("284 sites, 265 horizontal edges, 629 exact equations, 530 lower bounds > 2/5.")


def sign(i):
    return 1 if i % 2 == 0 else -1


def neighbors(point):
    i, j = point
    return [(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1),
            (i - sign(j), j - sign(i))]


def direction(point, other):
    """Polar angle in units of 15 degrees at theta = 15 degrees."""
    i, j = point
    x, y = other
    if j == y:
        return (sign(min(i, x)) + 12 * (x < i)) % 24
    if i == x:
        return (6 - sign(min(j, y)) + 12 * (y < j)) % 24
    return {(1, 1): 3, (1, -1): 21, (-1, 1): 9, (-1, -1): 15}[x-i, y-j]


def cycles(path, old, turn):
    for point in neighbors(path[-1]):
        angle = direction(path[-1], point)
        step = (angle - old) % 24
        if not 0 < step < 12 or turn + step >= 24:
            continue
        if point == path[0]:
            if len(path) >= 3 and 0 < 24 - turn - step < 12:
                yield path
        elif point not in path:
            yield from cycles(path + [point], angle, turn + step)


def canonical(path):
    a = min(x for x, y in path) // 2 * 2
    b = min(y for x, y in path) // 2 * 2
    return frozenset((x - a, y - b) for x, y in path)


def check_faces():
    found = set()
    expected = set()
    for i in range(2):
        for j in range(2):
            point = (i, j)
            for nxt in neighbors(point):
                for path in cycles([point, nxt], direction(point, nxt), 0):
                    if all(len(set(neighbors(u)) & set(path)) == 2 for u in path):
                        found.add(canonical(path))

            cell = {(i+x, j+y) for x in (0, 1) for y in (0, 1)}
            if i != j:
                expected.add(canonical(cell))
            else:
                corners = [(i, j), (i+1, j+1)] if i == 0 else [(i+1, j), (i, j+1)]
                for corner in corners:
                    expected.add(canonical(cell - {corner}))
                block = {(i+x, j+y) for x in range(-1, 3) for y in range(-1, 3)}
                omit = {(i-1, j+2), (i+2, j-1)} if i == 0 else {(i-1, j-1), (i+2, j+2)}
                expected.add(canonical(block - cell - omit))

            ring = {(i+x, j+y) for x in range(-1, 2) for y in range(-1, 2)}
            skip = (i+sign(j), j+sign(i))
            expected.add(canonical(ring - {point, skip}))

    assert found == expected
    sizes = {k: sum(len(p) == k for p in found) for k in (3, 4, 7, 10)}
    assert sizes == {3: 4, 4: 2, 7: 4, 10: 2}
    print("Chordless convex faces up to even translation:", sizes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not use -O. This certificate uses assertions.")
    check_stress()
    check_faces()
