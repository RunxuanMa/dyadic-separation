"""Exact geometry and two-edge support checks in Q(sqrt(3)). Run with python3."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random


def point(j, i):
    # (x, y/sqrt(3))
    return Q(2*i - j, 2), Q(-j, 2)


def sub(u, v):
    return u[0] - v[0], u[1] - v[1]


def add(u, v):
    return u[0] + v[0], u[1] + v[1]


def mult(a, v):
    return a * v[0], a * v[1]


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def check(positions, t, rng):
    # b = sqrt(3) * r
    c, r = (1-3*t*t)/(1+3*t*t), 2*t/(1+3*t*t)
    assert c*c + 3*r*r == 1 and 0 < 300*r*r < 1
    x = {p: point(*p) for p in positions}
    anchors = {}
    parents = {}
    joins = set()
    for j, i in positions:
        p = j, i
        left, right = (j-1, i-1), (j-1, i)
        if i == 0:
            left = -1, j
            anchors[left] = add(x[p], (-c, r))
            joins.add(frozenset((p, left)))
        if i == j:
            right = -2, j
            anchors[right] = add(x[p], (c, r))
            joins.add(frozenset((p, right)))
        parents[p] = (left, right)
    x.update(anchors)
    for p, q in combinations(x, 2):
        a, b = sub(x[p], x[q])
        d = a*a + 3*b*b
        assert d >= 1
        if (p in positions) != (q in positions):
            assert (d == 1) == (frozenset((p, q)) in joins)

    body = {p: (Q(rng.randrange(-9999, 10000), 10000), Q(rng.randint(1, 7)))
            for p in positions}
    total = sum(v[1] for v in body.values())
    resulting = {p: body.get(p, (Q(0), Q(0))) for p in x}
    forces = []
    for p in sorted(positions, reverse=True):
        l, h = parents[p]
        e, f = sub(x[l], x[p]), sub(x[h], x[p])
        force = resulting[p]
        d = det(e, f)
        for j, rate, v in ((l, det(force, f)/d, e), (h, det(e, force)/d, f)):
            assert rate > 0
            forces.append((p, j, rate))
            resulting[j] = add(resulting[j], mult(rate, v))

    # Reconstruct every station force independently from the edge list.
    res = body.copy()
    for p, q, rate in forces:
        rvec = mult(rate, sub(x[q], x[p]))
        res[p] = sub(res[p], rvec)
        if q in res:
            res[q] = add(res[q], rvec)
    assert all(v == (0, 0) for v in res.values())
    head = sum(w for p, q, w in forces if q in anchors and p == (0, 0))
    rest = sum(w for p, q, w in forces if q in anchors and p != (0, 0))
    assert (head + rest)*r == total
    assert rest*(c+r) <= 2*total
    assert head*r*(c+r) >= (c-r)*total
    return len(x)*(len(x)-1)//2


if __name__ == "__main__":
    rng = Random(7559)
    variants, checks = 0, 0
    for k in range(13):
        full = {(j, i) for j in range(k+1) for i in range(j+1)}
        for mode in ("all", "arbitrary", "rim"):
            if mode == "all":
                chosen = full
            else:
                chosen = {(k, 0), (k, k)}
                if mode == "arbitrary":
                    chosen.update(p for p in sorted(full) if rng.randrange(5) == 1)
                for j in range(k, 0, -1):
                    for i in range(j+1):
                        if (j, i) in chosen:
                            chosen.update(p for p in ((j-1, i-1), (j-1, i)) if p in full)
            for t in (Q(1, 35), Q(1, 500), Q(1, 10**12)):
                checks += check(chosen, t, rng)
                variants += 1
    print(f"OK, {variants} inputs, {checks} exact pair checks, all free sites balanced")
