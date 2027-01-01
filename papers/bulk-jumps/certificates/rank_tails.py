"""Finite dual checks on ranks in RankTails, without table addition.

The signs of the dual multipliers and the work identity are checked over
the rationals. Labels on lower arms are sorted in the physical direction.
Requires numpy and scipy. These tests check signs in the finite problem.
"""
from fractions import Fraction
from itertools import product
from random import Random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from star_budget import Grid, forces
from outer_transfer import tree


def dual_test(grid, rays, rng):
    ports = (1, 2, 4, 5)
    labels = {k: sorted([t for h, t in rays if h == k], reverse=(k < 3))
              for k in ports}
    c, b, a, d = (len(labels[k]) for k in ports)
    e = sum(k == 0 for k, _ in rays)
    w = sum(k == 3 for k, _ in rays)
    assert c+b == a+d and b+w == d+e and a+w == c+e
    test = []
    for x, y in product(range(c+1), range(b+1)):
        lo, hi = max(0, x+y-d), min(a, x+y, e+x)
        assert lo <= hi
        if x+y:
            test.extend((x, y, u, x+y-u) for u in range(lo, hi+1))
    if not test:
        return 0, 0
    i, j, z = zip(*[(i, j, z) for i, row in enumerate(grid.rows)
                    for j, z in row])
    mat = coo_matrix((z, (i, j)), shape=(len(grid.rows), grid.n)).tocsr()
    count = switches = 0
    for x, y, u, v in rng.sample(test, min(3, len(test))):
        obj = [0]*grid.n
        for k, t in rays:
            for j, z in grid.ray(k, t):
                obj[j] += z
        for k, size in zip(ports, (x, y, u, v)):
            side = -1 if k < 3 else 1
            for t in labels[k][:size]:
                for j, z in grid.ray(k, t, -1) + grid.side(k, side):
                    obj[j] += z
        sol = linprog(obj, A_ub=mat, b_ub=np.zeros(mat.shape[0]),
                      bounds=(None, None), method='highs')
        assert sol.success
        for row, value in zip(grid.rows, sol.ineqlin.marginals):
            if value:
                weight = Fraction(float(value)).limit_denominator(10**6)
                assert weight <= 0
                for j, z in row:
                    obj[j] -= weight*z
        assert not any(obj)
        count += 1
        switches += x != u
    return count, switches


if __name__ == '__main__':
    rng = Random(46793)
    total = switched = 0
    for size in (1, 2, 3):
        grid = Grid(size)
        for i in range(180):
            arms = (forces(size, rng) if i % 2 else
                    tree(size, rng, 1, i//2 % 2))
            rot = rng.randrange(6)
            rays = [((k+rot) % 6, t) for k, t in arms]
            n, s = dual_test(grid, rays, rng)
            total += n
            switched += s
    print("rank tail dual certificates", total, "changing axis", switched)
