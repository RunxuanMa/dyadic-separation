"""Integer checks of the seven cases in OneLine.md.

The boundary slopes are evaluated on lattice vertices, not inferred
from the table. All edge coefficients are represented twice over.
"""

assert __debug__
w = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def norm(ee):
    return tuple(sorted(tuple(sorted(e)) for e in ee))


def tri(a, b):
    if b - a < 2:
        return [()]
    return [
        norm(((a, i, b),) + u + v)
        for i in range(a + 1, b)
        for u in tri(a, i)
        for v in tri(i, b)
    ]


def diag(ts):
    return norm(
        set(
            tuple(sorted((t[i - 1], t[i - 2])))
            for t in ts
            for i in range(3)
            if abs(t[i - 1] - t[i - 2]) not in [1, 5]
        )
    )


def h(L, r, x):
    return max(0, det(w[L], x) - r)


def WT(ch, x, m):
    p = h(0, m, x)
    if ch == "A":
        return p + h(3, 0, x)
    if ch == "B":
        return p + h(2, 1, x) + h(4, 0, x)
    if ch == "C":
        return p + h(2, 1, x) + h(4, 1, x)
    if ch == "E":
        return p + h(2, 0, x) + h(4, -1, x)
    assert ch == "Q"
    return p + h(3, -m, x)


cases = {
    "15 25 35": ("A", "15 25"),
    "15 24 25": ("A", "15"),
    "13 15 35": ("CEQ", "35"),
    "02 25 35": ("B", "35"),
    "03 13 35": ("EQ", ""),
    "02 03 35": ("B", "02"),
    "13 14 15": ("fan", ""),
}


def code(edges):
    return " ".join("".join(str(i) for i in e) for e in edges)


def check(t, weights, loss, m):
    n = len(weights)

    def f(x):
        return sum(WT(ch, x, m) for ch in weights)

    v = [f(x) for x in w]
    # Charge for the long edge is eta*D per test, twice that for Q.
    c = weights.count("Q") + sum(
        v[i] * (sum(i in face for face in t) - 2) for i in range(6)
    )
    assert c == 1
    delta = {}
    for i in range(6):
        j = (i + 1) % 6
        delta[tuple(sorted((i, j)))] = 2 * f(add(w[i], w[j])) - v[i] - v[j]
    for face in t:
        assert max(v[i] for i in face) - min(v[i] for i in face) <= n
        for i, p in enumerate(face):
            a, b = sorted((face[i - 1], face[i - 2]))
            delta[a, b] = delta.get((a, b), 0) + 2 * v[p] - v[a] - v[b]
    bad = norm(k for k, d in delta.items() if d < 0)
    assert min(delta.values()) >= -2 and code(bad) == loss
    if weights == "CEQ":
        assert sum(3 in f and 5 in f for f in t) == 2


def main():
    T = tri(0, 5)
    assert len(T) == len(set(T)) == 14
    done = set()
    for t in T:
        key = code(diag(t))
        if key not in cases:
            continue
        done.add(t)
        done.add(norm(tuple((3 - i) % 6 for i in face) for face in t))
        weights, loss = cases[key]
        if weights == "fan":
            assert all(1 in face for face in t)
            continue
        # The ring and the exterior vertex across each ring edge have |j|<=2.
        for m in [1, 2]:
            check(t, weights, loss, m)
    assert set(T) == done
    print("verified", len(T), "triangulations")


if __name__ == "__main__":
    main()
