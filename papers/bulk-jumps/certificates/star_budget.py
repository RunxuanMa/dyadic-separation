
"""Finite, first-order junction tests for StarShift and StarBudget.

The model is a reference triangular lattice with a velocity (u,v) at each
site.  It is not a positive-gap finite optimum.  Each linear program merely
finds data.  We then use integers and fractions for the projection, work,
force and budget checks.  Requires numpy and scipy.  Set STAR_TESTS=700
to repeat the larger batch.  The sample is not an exhaustive classification.
"""
from fractions import Fraction
from itertools import product
from math import lcm
from os import environ
from random import Random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In axial coordinates i,j the Cartesian point is (i+j/2, alpha*j).
D = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
# Projections measured in units of alpha, i.e. twice the mark.
R = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


def offset(x, k):
    return x[0]*D[k][1] - x[1]*D[k][0]


def forces(L, rng):
    """A particle follows an upward NE (label i) or NW (label i+j)
    line.  Change directions in pairs via an intervening horizontal
    bar or singly by transmitting to the east or west ray.
    """
    a = [rng.randint(-L, 1) for _ in range(rng.randint(1, 3))]
    b = [rng.randint(-1, L) for _ in range(rng.randint(1, 3))]
    rays = [(4, -p) for p in a] + [(5, -q) for q in b]
    for t in range(-L, L+1):
        pairs = [(p, q) for p in a for q in b if p < q-t <= L and p+t >= -L]
        if pairs and rng.randrange(2):
            p, q = rng.choice(pairs)
            a.remove(p)
            b.remove(q)
            a.append(q-t)
            b.append(p+t)
        elif rng.randrange(3) == 0:
            turns = ([(p, 1) for p in a if abs(p+t) <= L] +
                     [(q, 0) for q in b if abs(q-t) <= L])
            if turns:
                s, mode = rng.choice(turns)
                if mode:
                    a.remove(s)
                    b.append(s+t)
                    rays.append((0, -t))
                else:
                    b.remove(s)
                    a.append(s-t)
                    rays.append((3, t))
    rays += [(1, p) for p in a] + [(2, q) for q in b]
    for u in (0, 1):
        assert sum(D[k][u] for k, _ in rays) == 0
    assert sum(t for _, t in rays) == 0  # moment balance
    return rays


def radius(x):
    return max(abs(x[0]), abs(x[1]), abs(sum(x)))


class Grid:
    def __init__(self, L):
        # Outside radius r, one value per sector and per parallel track
        # within L of each arm.  Include both external layers r, r+1.
        r = 2*L+2

        def name(x):
            if radius(x) < r:
                return ('i', *x)
            for k in range(6):
                t, t1 = offset(x, k), offset(x, (k+1) % 6)
                if abs(t) <= L and t1 > 0:
                    return ('r', k, t)
                if t < -L and t1 > L:
                    return ('s', k)
            raise ValueError(x)

        sites = [x for x in product(range(-r-1, r+2), repeat=2)
                 if radius(x) <= r+1]
        names = sorted({name(x) for x in sites})
        self.ids = {key: 2*j for j, key in enumerate(names)}
        self.n = 2*len(names)
        idx = {x: self.ids[name(x)] for x in sites}
        edges = set()
        for x in sites:
            for k in range(3):
                y = x[0]+D[k][0], x[1]+D[k][1]
                if y in idx and idx[x] != idx[y]:
                    edges.add((idx[x], idx[y], k))
        self.rows = [self.proj(i, k) + self.proj(j, k, -1)
                     for i, j, k in sorted(edges)]

    def proj(self, i, k, f=1):
        return [(i+j, f*z) for j, z in enumerate(R[k]) if z]

    def ray(self, k, t, f=1):
        return self.proj(self.ids['r', k, t], k, f)

    def side(self, k, sign, f=1):
        return self.proj(self.ids['s', (k-(sign < 0)) % 6], k, f)

    def sample(self, arms, rng, price):
        k, t = rng.choice(arms)
        rows = self.rows + [sum((self.ray(*arm) for arm in arms), [])]
        for sig in (-1, 1):
            rows.append(self.side(k, sig) + self.ray(k, t, -1) + [(self.n, 1)])
        obj = np.zeros(self.n+1)
        obj[-1] = -1
        for j, _ in arms:
            for i, c in self.side(j, 1) + self.side(j, -1):
                obj[i] += price*c/2
        a, b, c = zip(*[(i, j, v) for i, row in enumerate(rows) for j, v in row])
        mat = coo_matrix((c, (a, b)), shape=(len(rows), self.n+1)).tocsr()
        lp = linprog(obj, A_ub=mat, b_ub=np.zeros(len(rows)),
                     bounds=[(-1, 1)]*self.n + [(-8, 8)], method='highs')
        assert lp.success
        y = [Fraction(float(v)).limit_denominator(100000) for v in lp.x[:-1]]
        scale = lcm(*(v.denominator for v in y))
        return [int(v*scale) for v in y]


def check(grid, arms, field):
    def val(row):
        return sum(c*field[i] for i, c in row)

    def side(k, sig):
        return val(grid.side(k, sig))

    assert all(val(row) <= 0 for row in grid.rows)
    tags = [[val(grid.ray(k, t)) for j, t in arms if j == k] for k in range(6)]
    assert sum(map(sum, tags)) == 0
    mass = list(map(len, tags))
    up, low = [], []
    for k in range(6):
        x, y = sorted((side(k, -1), side(k, 1)))
        up.append(sum(max(0, z-y) for z in tags[k]))
        low.append(sum(max(0, x-z) for z in tags[k]))
    # Both the six parallel and the six open angular sectors.
    total = 0
    cost = 0
    for e in range(6):
        v = D[e]
        w = D[(e+1) % 6]
        for shift in (v, (v[0]+w[0], v[1]+w[1])):
            S = sum(side(k, -offset(shift, k))-t
                    for k in range(6) if offset(shift, k) != 0 for t in tags[k])
            assert S >= 0
            if shift != v:
                continue
            m = (e+3) % 6
            lam = sum(mass[(e+j) % 6] for j in (1, 2))
            factor = Fraction(lam, mass[e]) if mass[e] else 0
            lhs = (max(0, up[e]-low[m]+factor*up[e]) +
                   max(0, up[m]-low[e]))
            assert lhs <= S
            total += lhs
            cost += S
    assert cost == 2*sum(side(k, 1)+side(k, -1) for k, _ in arms)
    return int(total > 0)


def clips():
    for seq in product(range(-2, 3), repeat=5):
        a, b = sorted((seq[0], seq[-1]))
        tv = lambda row: sum(abs(x-y) for x, y in zip(row, row[1:]))
        for i, j in product((0, 1), repeat=2):
            clipped = [x-i*max(0, x-b)+j*max(0, a-x) for x in seq]
            assert tv(clipped)+2*i*(max(seq)-b)+2*j*(a-min(seq)) <= tv(seq)


if __name__ == '__main__':
    clips()
    rng = Random(44444)
    count = positive = 0
    for L in (1, 2, 3):
        grid = Grid(L)
        for it in range(int(environ.get('STAR_TESTS', '50'))):
            arms = forces(L, rng)
            field = grid.sample(arms, rng, (it % 3)*0.18)
            positive += check(grid, arms, field)
            count += 1
    print(count, 'networks verified,', positive, 'with positive terms')
