"""Rational regressions for the coordinate pieces and fee perturbation.

The cone test enumerates orientations. A closed flow certificate supplies
the positive gradient relation. The curved example uses actual signed fees.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

assert __debug__


def orientations():
    # On an equality group a graph edge is e_j-e_i. The two directions
    # to the extra node 0 encode opposite coordinate bounds or gradients.
    # A cone is a vector space iff each directed edge belongs to a cycle.
    # A nontrivial component without 0 then cannot be an acyclic order.
    n = 4
    nodes = range(n)
    pairs = list(combinations(range(1, n), 2))
    possible = [(0, i) for i in range(1, n)]+[(i, 0) for i in range(1, n)]+pairs
    tables = full = 0
    for bits in product([0, 1], repeat=len(possible)):
        edges = [e for e, bit in zip(possible, bits) if bit]
        paths = {(i, i): [] for i in nodes}
        for i, j in edges:
            paths[i, j] = [(i, j)]
        for t in nodes:
            for i, j in product(nodes, repeat=2):
                if (i, t) in paths and (t, j) in paths:
                    paths.setdefault((i, j), paths[i, t]+paths[t, j])
        linear = all((j, i) in paths for i, j in edges)
        tight, fixed = set(edges), set(nodes)-{0}
        for x in product((-1, 0, 1), repeat=n-1):
            v = (0, *x)
            if all(v[i] <= v[j] for i, j in edges):
                tight = {e for e in tight if v[e[0]] == v[e[1]]}
                fixed = {i for i in fixed if v[i] == 0}
        assert linear == (len(tight) == len(edges))
        if linear:
            assert fixed == {i for e in edges for i in e if i}
            counts = dict.fromkeys(edges, 0)
            for i, j in edges:
                for e in [(i, j)]+paths[j, i]:
                    counts[e] += 1
            assert all(m > 0 for m in counts.values())
            assert all(sum(((i == t)-(j == t))*m for (i, j), m in counts.items()) == 0
                       for t in nodes)
            full += 1
        tables += 1
    print("affine tables, linear cones:", tables, full)


def fee(*x):
    return (sum((b-a)**2 for a, b in zip((0, *x), (*x, 1)))-1)*F(1, 2)


def curved():
    # The first two active rows force t=1/2. Another active term on
    # x^2+y^2=1 has a two-sided tangent. Interior boxes free both entries.
    tests = probes = 0
    h = F(1, 2)
    for r in range(2, 13):
        for p in range(1, r):
            if gcd(p, r) != 1:
                continue
            x, y = F(r*r-p*p, r*r+p*p), F(2*r*p, r*r+p*p)
            assert fee(x, 0)+fee(y, 0) == 1
            l = min(x, y, 1-x, 1-y)/4
            for sign in (-1, 1):
                u, v = x-sign*l*y, y+sign*l*x
                assert fee(u, 0)+fee(v, 0)-1 == l*l
                radius = l*l/32
                for i, j, a, b in product((-1, 0, 1), repeat=4):
                    # Shift from a boundary law by independent errors,
                    # and test independent box coordinates.
                    a1 = u+(i+a)*radius
                    b1 = v+(j+b)*radius
                    assert 0 < a1 < 1 and 0 < b1 < 1
                    assert fee(a1, 0)+fee(b1, 0)-1 > 2*radius
                    for t in (h-radius, h, h+radius):
                        primary = min(fee(t, 0), fee(1-t, 0))
                        assert min(primary, fee(a1, 0)+fee(b1, 0)-2*radius-3*h/2) == primary
                        probes += 1
                for a, b in product(range(-4, 5), repeat=2):
                    # A price on the critical curve has gradient parallel
                    # to (x,y), hence only two possible values per direction.
                    if -a*y+b*x == 0:
                        assert (a*x+b*y)**2 == a*a+b*b
                    else:
                        assert min(a*(x+s*l*y)+b*(y-s*l*x) for s in (-1, 1)) < a*x+b*y
                    tests += 1
    print("price directions, signed box probes:", tests, probes)


def last_two():
    # Only the final three columns are used. Enumerate cumulative laws
    # and include two exterior zero rows. After reflection the same
    # statement applies to the first three.
    from itertools import combinations_with_replacement
    sequences = [(F(0),)*2+tuple(F(i, 3) for i in a)+(F(1),)*2
                 for a in combinations_with_replacement(range(4), 5)]
    tables = losses = 0
    for x, y in product(sequences, repeat=2):
        if any(a > b for a, b in zip(x, y[1:])):
            continue
        z = (F(0),)+y[:-1]
        j = next(t for t, b in enumerate(y) if b)
        s = next(t for t, (a, b) in enumerate(zip(x, y)) if a or b)
        assert j in (s, s+1)
        e = F(1, 7)
        a = [F(0)]*(s-2)+[e*e/8]+[e]*(len(y)-s+1)
        yp = [max(b, u) for b, u in zip(y, a)]
        zp = [F(0)]+yp[:-1]
        assert all(u <= v for u, v in zip(x, yp[1:]))
        assert all(u <= v for u, v in zip(yp, yp[1:]))
        for t, (b, c, d, cp, dp) in enumerate(zip(x, y, z, yp, zp)):
            gain = fee(b, cp, dp)-fee(b, c, d)
            if t < s:
                assert gain >= 3*a[t]**2/4
            if gain < 0:
                assert s <= t <= j and max(b, c) > 0 and d == 0
                losses += 1
        tables += 1
    print("terminal triples, possible losses:", tables, losses)


if __name__ == "__main__":
    orientations()
    curved()
    last_two()
