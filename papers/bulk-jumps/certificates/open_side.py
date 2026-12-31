"""OpenSide (2) finite dual tests and exact SplitTurn contact checks.

The LP only proposes multipliers. We verify their signs and the identity
over the rationals, without constructing a switched network. The second
test uses rational Cartesian (x, y/alpha) coordinates on a patch of the
actual shifted lattice and its stressed rays. Neither test proves a limit
nor computes a global optimum. Requires scipy and numpy.
"""
from fractions import Fraction as F
from random import Random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from star_budget import D, Grid, forces
from outer_transfer import tree


def pair(g, arms, chosen):
    obj = [0]*g.n

    def add(row):
        for u, z in row:
            obj[u] += z

    w = sum(k == 3 for k, _ in arms)
    e = sum(k == 0 for k, _ in arms)
    top = sorted(y for k, y in arms if k == 2)
    down = sorted(-y for k, y in arms if k == 5)
    assert w + len(top) == e + len(down)
    # Original work plus the east charge minus the chosen signed gaps.
    for k, y in arms:
        add(g.ray(k, y))
        if k == 0:
            add(g.ray(k, y, -1))
            add(g.side(1, -1))
            add(g.side(5, 1))
    for i in chosen:
        add(g.side(2, -1))
        add(g.ray(2, top[i], -1))
        if w + i < len(down):
            add(g.side(5, 1))
            add(g.ray(5, -down[w+i], -1))

    x, y, v = zip(*[(i, j, t) for i, row in enumerate(g.rows)
                    for j, t in row])
    mat = coo_matrix((v, (x, y)), shape=(len(g.rows), g.n)).tocsr()
    sol = linprog(obj, A_ub=mat, b_ub=np.zeros(mat.shape[0]),
                  bounds=(None, None), method='highs')
    assert sol.success
    res = obj[:]
    for row, d in zip(g.rows, sol.ineqlin.marginals):
        if d:
            f = F(float(d)).limit_denominator(10**6)
            assert f <= 0
            for i, z in row:
                res[i] -= f*z
    assert all(not x for x in res)


def split_turn(x, radius=5):
    # g = sqrt(3)*x/(1+3*x^2), c^2+4*g^2=1.
    c = (1-3*x*x)/(1+3*x*x)
    sg, g_alpha = 3*x/(1+3*x*x), 2*x/(1+3*x*x)
    assert c*c + 3*g_alpha*g_alpha == 1 and 0 < sg*sg <= F(3, 1600)

    def pos(p, t):
        if p <= 0 and p+t <= 0:
            a, b = -sg, g_alpha
        elif p > 0 and t <= 0:
            a, b = -sg+c-1, -g_alpha
        else:
            assert t > 0 and p+t > 0
            a = b = 0
        return p+F(t, 2)+a, t+b

    def vec(i, j):
        a, b = pos(*i)
        u, v = pos(*j)
        return u-a, v-b

    def norm2(v):
        return v[0]**2+F(3, 4)*v[1]**2

    box = range(-radius, radius+1)
    sites = [(p, t) for p in box for t in box]
    for i, u in enumerate(sites):
        for v in sites[:i]:
            assert norm2(vec(u, v)) >= 1

    l, r, d = c-g_alpha, c+g_alpha, 2*g_alpha
    origin, one = (0, 0), (1, 0)
    forces_at = {}

    def bar(i, j, weight):
        a, b = vec(i, j)
        assert weight > 0 and norm2((a, b)) == 1
        for k, sign in ((i, 1), (j, -1)):
            f, h = forces_at.get(k, (0, 0))
            forces_at[k] = f+sign*weight*a, h+sign*weight*b

    bar(origin, one, 1)
    tips = set()
    for u, k, weight in [(origin, 4, l), (origin, 2, r),
                         (one, 0, r), (one, 4, d)]:
        for _ in range(radius):
            v = u[0]+D[k][0], u[1]+D[k][1]
            bar(u, v, weight)
            u = v
        tips.add(u)
    assert {u for u, f in forces_at.items() if f != (0, 0)} == tips


if __name__ == '__main__':
    rng = Random(27353)
    count = no_east = 0
    for size in (1, 2, 3):
        grid = Grid(size)
        for i in range(350):
            arms = (forces(size, rng) if i % 2
                    else tree(size, rng, 1, i//2 % 2))
            rot = rng.randrange(6)
            arms = [((k+rot) % 6, t) for k, t in arms]
            m = sum(k == 2 for k, _ in arms)
            if not m:
                continue
            pair(grid, arms, rng.sample(range(m), rng.randint(1, m)))
            count += 1
            no_east += all(k != 0 for k, _ in arms)
    print("dual certificates", count, "without east", no_east)
    for denom in (70, 101, 1000, 10**7):
        split_turn(F(1, denom))
    print("exact split turns", 4)
