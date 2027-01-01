"""Independent finite dual checks for SameSideFlux (1).

The input consists of actual terminal labels of a triangular truss.  No
Horn test, hive, rerouting, radial averaging or selection of inlet ranks
is used.  Check the stronger unbalanced-work inequality for arbitrary
velocities in the finite model of star_budget.  scipy finds the dual and
every coefficient and every sign is then verified over the rationals.
This does not verify a continuum limit or global optimality.
"""
from fractions import Fraction
from random import Random

from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from outer_transfer import tree
from star_budget import Grid, forces


def certify(grid, rays, side, selected):
    # Objective = original work minus selected outlet excesses
    # plus all positive inlet excesses.  Lower ports point outward.
    rows = grid.rows[:]
    cost = [0]*grid.n
    for i, (k, t) in enumerate(rays):
        if i in selected:
            assert k in (1, 2)
            row = grid.side(k, side)
        else:
            row = grid.ray(k, t)
        for j, x in row:
            cost[j] += x
        if k in (4, 5):
            j = len(cost)
            cost.append(1)
            rows.extend(([(j, -1)],
                         grid.side(k, -side)+grid.ray(k, t, -1)+[(j, -1)]))
    a, b, z = zip(*[(i, j, v) for i, row in enumerate(rows) for j, v in row])
    matrix = coo_matrix((z, (a, b)), shape=(len(rows), len(cost))).tocsr()
    result = linprog(cost, A_ub=matrix, b_ub=[0]*len(rows),
                     bounds=(None, None), method='highs')
    assert result.success, (rays, side, selected, result.message)
    for row, factor in zip(rows, result.ineqlin.marginals):
        if factor:
            f = Fraction(float(factor)).limit_denominator(10**6)
            assert f <= 0
            for j, v in row:
                cost[j] -= f*v
    assert not any(cost)


def main():
    rng = Random(885179)
    tests = both = six = interior = 0
    for size in range(1, 4):
        grid = Grid(size)
        for q in range(220):
            rays = forces(size, rng) if q % 3 else tree(size, rng, 1, q % 2)
            if q % 4 == 0:
                rays += tree(size, rng, 1, 1-q % 2)
            turn = rng.randrange(6)
            rays = [((k+turn) % 6, t) for k, t in rays]
            ports = [[i for i, (k, _) in enumerate(rays) if k == h]
                     for h in (1, 2)]
            indices = ports[0]+ports[1]
            if not indices:
                continue
            for side in (-1, 1):
                chosen = set(rng.sample(indices, rng.randint(1, len(indices))))
                certify(grid, rays, side, chosen)
                tests += 1
                both += all(chosen.intersection(port) for port in ports)
                six += len({k for k, _ in rays}) == 6
                # Selected outlet strictly away from the selected side,
                # with a skipped terminal at a strictly closer label.
                interior += any(side*(rays[i][1]-rays[j][1]) > 0
                                for port in ports for i in port if i in chosen
                                for j in port if j not in chosen)
    print('rational dual certificates', tests, 'both exits', both,
          'six arms', six, 'not terminal tails', interior)


if __name__ == '__main__':
    main()
