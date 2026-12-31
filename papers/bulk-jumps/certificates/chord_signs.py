"""Finite checks for ChordSigns.md. All comparisons use exact arithmetic."""
from fractions import Fraction as F
from itertools import product
from random import Random


def cyclic(n):
    for r in range(n + 1):
        word = (1,) * r + (-1,) * (n-r)
        turns = [[0]*(i+1) for i in range(n+1)]
        words = [word[i:]+word[:i] for i in range(n)]
        for w in words:
            at = 0
            for i in range(1, n):
                at += int(w[i-1] > 0)
                turns[i][at] += w[i-1] - w[i]
        assert sum(w[0] for w in words) == sum(w[-1] for w in words) == 2*r-n
        for i in range(1, n):
            turns[i][min(i, r)] -= 2
            turns[i][max(0, i-(n-r))] += 2
            assert not any(turns[i])


def increments(z):
    return [b-a for a, b in zip(z, z[1:])]


def dot(a, b):
    assert len(a) == len(b)
    return sum(x*y for x, y in zip(a, b))


def gain(slopes, signs):
    # Enumerate the vertices instead of using the sorting formula.
    return max(-dot(slopes, alt) for alt in product((-1, 1), repeat=len(signs))
               if sum(alt) == sum(signs))


def test_piece(z, signs, h):
    d = increments(z)
    dh = increments([h(t) for t in z])
    ratios = [F(b, a) if a else F(0) for a, b in zip(d, dh)]
    assert all(0 <= r <= 1 for r in ratios)
    avg = dot(ratios, signs)/sum(ratios) if any(ratios) else F(0)
    w = [(1-r)*e + r*avg for r, e in zip(ratios, signs)]
    assert all(-1 <= u <= 1 for u in w) and sum(w) == sum(signs)
    g = gain(d, signs)
    assert g >= -dot(d, w)
    s = g + dot(d, signs)
    assert s >= 0 and dot(signs, dh) <= s + avg * sum(dh)
    return g


def test_extension(d, signs, knots):
    n = len(signs)
    g = {(a, b): gain(d[a:b], signs[a:b]) for a in range(n+1)
         for b in range(a, n+1)}
    # Old values are allowed an error of one on every pair.
    v = {i: g[0, i] - int(i % 2) for i in knots}
    u = {j: max(v[i] + g[i, j] for i in knots if i <= j) for j in range(n+1)}
    assert all(0 <= u[i]-v[i] <= 1 for i in knots)
    assert all(u[j]-u[i] >= t for (i, j), t in g.items())


def paths():
    rng = Random(7315927)
    for it in range(2600):
        n = rng.randint(1, 8)
        knots = sorted({0, n} | {i for i in range(n+1) if rng.randrange(2)})
        vals = [rng.randint(-5, 5) for _ in knots]
        z = []
        for a, b, x, y in zip(knots, knots[1:], vals, vals[1:]):
            z.extend(F((b-i)*x+(i-a)*y, b-a) for i in range(a, b))
        z.append(F(vals[-1]))
        signs = [rng.choice((-1, 1)) for _ in range(n)]
        if it < 250:
            test_extension(increments(z), signs, knots)
        c = max(vals[0], vals[-1], rng.randint(-5, 1))
        h = lambda x: max(0, x-c)
        test_piece(z, signs, lambda x: min(F(3, 2), max(-1, x/F(2))))
        events = [i for i in knots if rng.randrange(2)]
        legs = [0]+events+[n]
        rise = sum(F(rng.randint(1, 3), 2) for _ in events)
        delta_v = rise
        for a, b in zip(legs, legs[1:]):
            delta_v += test_piece(z[a:b+1], signs[a:b], h)
        slack = delta_v - rise + dot(signs, increments(z))
        assert dot(signs, increments([h(t) for t in z])) <= (
            slack + 2*sum(h(z[i]) for i in events))
    return it+1


def old_sign():
    z, signs = [0, 1, 0], [1, -1]
    rise = 2
    delta_v = gain([1], [1])+rise+gain([-1], [-1])
    slack = delta_v - rise + dot(signs, increments(z))
    assert dot(signs, increments(z)) == slack + 2*z[1] > slack + 2*z[1] - rise


if __name__ == "__main__":
    for length in range(1, 41):
        cyclic(length)
    old_sign()
    print("cyclic rotations up to", length, "and", paths(), "paths OK; old sign fails")
