"""Integral checks for a six- or seven-vertex opening in the lattice.

Boundary vertices are named 0 through 5; vertex 6, if present, is
the sum of the endpoints of the edge opened to the outside.
"""

from itertools import combinations
from one_line import w, add, tri

assert __debug__


def xy(p):
    i, j = p
    return j, i + j


def patch(side=None):
    pts = w[:]
    base = [2] * 6
    order = list(range(6))
    if side is not None:
        assert side in (0, 1)
        pts.append(add(w[side], w[side + 1]))
        order.insert(side + 1, 6)
        base.append(1)
        base[side] += 1
        base[side + 1] += 1
    return pts, order, base


def openings(side=None):
    pts, order, base = patch(side)
    outer = {}
    for z, j in enumerate(order):
        i = order[z - 1]
        p, q = pts[i], pts[j]
        step = (q[0] - p[0], q[1] - p[1])
        outer[tuple(sorted((i, j)))] = add(p, w[w.index(step) - 1])
    assert sum(base) == 3 * (len(order) - 2)
    assert (0, 0) not in outer.values()
    ts = tri(0, len(order) - 1)
    assert len(set(ts)) == len(ts) == (14 if side is None else 42)
    seen = 0
    for item in ts:
        faces = [tuple(sorted(order[i] for i in t)) for t in item]
        if side is not None and any(
            side in f and side + 1 in f for f in faces
        ):
            continue
        seen += 1
        d = [sum(i in f for f in faces) - b for i, b in enumerate(base)]
        assert not sum(d)
        yield pts, outer, faces, d
    assert seen == (14 if side is None else 28)


def passes(data, W, gain):
    pts, outer, faces, d = data
    v = [W(p) for p in pts]
    q = gain + sum(x * y for x, y in zip(v, d))
    opposite = {e: [W(t)] for e, t in outer.items()}
    for face in faces:
        if max(v[i] for i in face) - min(v[i] for i in face) > 1:
            return False
        for j, k in combinations(face, 2):
            i = sum(face) - j - k
            opposite.setdefault((j, k), []).append(v[i])
    assert all(len(z) == 2 for z in opposite.values())
    c = {(j, k): sum(z) - v[j] - v[k] for (j, k), z in opposite.items()}
    return q >= 2 and min(c.values()) >= -1 and all(c[e] >= 0 for e in outer)


def fans(t):
    return frozenset.intersection(*(frozenset(u) for u in t))


def remaining(side, tests):
    return [
        data[2]
        for data in openings(side)
        if not any(passes(data, f, g) for f, g in tests)
    ]


def weights(a, b=0):
    def f(p):
        x, y = xy(p)
        z = max(x - a, 0)
        return {
            "A": z + max(0, -x),
            "U": z + max(0, -x, -y),
            "V": z + max(0, -x, y - x),
            "B": z + max(0, -y),
            "C": z + max(0, y - x),
            "D": z + max(0, -y) + max(0, y - x),
            "E": z + max(0, 1 - y) + max(0, y - x),
            "T": z + max(0, b - x, b - y),
        }
    return f


def only(side, a, b, single, double, allowed):
    f = weights(a, b)
    tests = [
        (lambda p, i=i: f(p)[i], 1 if i in single else 2)
        for i in single + double
    ]
    todo = remaining(side, tests)
    assert sorted(tuple(fans(t)) for t in todo) == [(i,) for i in allowed]


def run():
    # x and y on all relevant vertices have absolute value <= 3.
    for side in (None, 0, 1):
        for pts, outer, _, _ in openings(side):
            for p in pts + list(outer.values()):
                assert max(map(abs, xy(p))) <= 3
    for a in (1, 2, 3):
        only(0, a, 0, "AUVDE", "", [])
        if a >= 2:
            only(1, a, 0, "AUVDE", "", [6])
        only(None, a, 0, "B", "AU", [0])
        if a >= 2:
            only(None, a, 0, "AUVBCD", "", [1, 2])
        for b in range(1, a):
            only(None, a, b, "AUB", "T", [1])
    # b >= 3 gives the same T on the ring and opposite vertices,
    # up to an additive constant. Then a >= 4 also gives zero F there.
    only(None, 4, 3, "AUB", "T", [1])
    print("verified all hexagon and expanded heptagon cases")


if __name__ == "__main__":
    run()
