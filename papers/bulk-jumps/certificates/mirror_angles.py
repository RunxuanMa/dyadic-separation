"""Exact local checks. Run with Python 3, no packages required.

Use rational coordinates (x, y/sqrt(3)). The pinned fan is an isolated
test problem. The two pinned sides do not stand for walls of a square.
"""
from fractions import Fraction as F
from itertools import product, combinations
import re


def plus(a, b):
    return (a[0] + b[0], a[1] + b[1])


def mul(t, a):
    return (t * a[0], t * a[1])


def minus(a, b):
    return plus(a, mul(-1, b))


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def norm2(a):
    return a[0] ** 2 + 3 * a[1] ** 2


def signed_sine(a):
    x, y = a
    return 2 * (3*x*x*y - 3*y**3) * (x**3 - 9*x*y*y)


def rot(a):
    return mul(F(1, 2), (a[0] - 3 * a[1], a[0] + a[1]))


def perp(a):
    # sqrt(3) times the quarter-turn, in the rational basis
    return (-3 * a[1], a[0])


def unit(t):
    return mul(1 / (1 + 3 * t * t), (1 - 3 * t * t, 2 * t))


def mirror():
    count = 0
    for t in map(lambda j: F(j, 251), range(-100, 101)):
        e = unit(t)
        for _ in range(6):
            assert norm2(e) == 1
            assert signed_sine(rot(e)) == signed_sine(e)
            for s in (-1, 1):
                f = (s * e[0], -s * e[1])
                assert signed_sine(f) == -signed_sine(e)
                normal = (1 + s) // 2
                assert perp(e)[normal] == perp(f)[normal]
                count += 1
            e = rot(e)
    return count


def words():
    valid = cases = 0
    for n in range(1, 10):
        for seq in product("LRDO", repeat=n):
            cases += 1
            if any(x in "LO" and y in "RO" for x, y in zip(seq, seq[1:])):
                continue
            if any(x in "LD" and y in "RD" for x, y in combinations(seq, 2)):
                continue
            assert re.fullmatch(r"R*O?(DO?)?L*", "".join(seq))
            assert sum(a != b or a in "OD" for a, b in zip(seq, seq[1:])) <= 4
            valid += 1
    return cases, valid


zero = (F(0), F(0))


def fan(n, bias):
    u = [unit(F(n - 1 - 2 * i + bias, 1024*n*n)) for i in range(n)]
    e = [rot(a) for a in u]
    f = [rot(a) for a in e]
    p = {(0, 0): zero}
    edges = set()
    for i in range(n):
        p[i+1, i+1] = plus(p[i, i], u[i])
        edges.add(((i, i), (i+1, i+1)))
    for k in range(1, n + 1):
        for j in range(n - k + 1):
            i = j + k
            p[i, j] = plus(p[i-1, j], e[i-1])
            assert p[i, j] == plus(p[i, j+1], f[j])
            edges.add(tuple(sorted(((i-1, j), (i, j)))))
            edges.add(tuple(sorted(((i, j+1), (i, j)))))
    for a, b in combinations(sorted(p), 2):
        dist = norm2(minus(p[a], p[b]))
        assert dist >= 1 and (dist == 1) == ((a, b) in edges)

    # Recompute the load at every unpinned vertex from the actual bars.
    loads = {((i, i), (i+1, i+1)): F(1) for i in range(n)}
    for k in range(n - 1):
        for j in range(1, n - k):
            i = j + k
            a, b, c = (i, j), (i+1, j), (i, j-1)
            force = zero
            for (s, t), load in loads.items():
                if a in (s, t):
                    h = s if a == t else t
                    force = plus(force, mul(load, minus(p[a], p[h])))
            v, w = minus(p[b], p[a]), minus(p[c], p[a])
            t, r = det(force, w) / det(v, w), det(v, force) / det(v, w)
            assert t > 0 and r > 0
            loads[tuple(sorted((a, b)))] = t
            loads[tuple(sorted((a, c)))] = r
    force = {a: zero for a in p}
    for a, b in edges:
        term = mul(loads.get((a, b), F(1)), minus(p[b], p[a]))
        force[a], force[b] = minus(force[a], term), plus(force[b], term)
    assert all(x == zero for (i, j), x in force.items() if j and i < n)
    return len(edges), len(p) * (len(p)-1) // 2


if __name__ == "__main__":
    print("support words (tested, retained)", words())
    print("rotation and mirror tests", mirror())
    samples = [fan(n, s*n) for n in range(2, 12) for s in (-2, -1, 0, 1, 2)]
    print("fans, bars, squared distances", len(samples), *map(sum, zip(*samples)))
