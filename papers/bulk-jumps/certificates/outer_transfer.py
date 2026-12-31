
"""Independent dual tests of the terminal inequality, using star_budget.

No path exchange algorithm is called. Given the original terminals alone,
the proposed new charges are computed by a stable sort. The projected
work inequality in each finite profile is certified directly as a positive
combination of the lattice and positive-part inequalities, with rational
coefficients. This checks the finite signs and assignments, not a limit
theorem. Requires scipy and numpy.
"""
from fractions import Fraction
from random import Random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from star_budget import D, Grid, forces, offset


def tree(depth, rng, mode, parity):
    def recur(x, k, n):
        if not n or mode and not rng.randrange(3):
            return [(k, offset(x,k))]
        y = (x[0]+D[k][0], x[1]+D[k][1])
        return recur(y, (k+1)%6, n-1) + recur(y, (k-1)%6, n-1)
    return sum((recur((0,0),k,depth) for k in range(parity,6,2)), [])


def certify(grid, rays, upper, d, chosen):
    s = 2*d-3  # -1 for A and +1 for B
    lower = sorted(((k,y) for k,y in rays if k in (4,5)),
                   key=lambda r: (r[0],-r[1]))
    assert len(upper) == len(lower)
    b = sum(k == 2 for k,_ in upper)
    a = sum(k == 4 for k,_ in lower)
    left, right = (b,len(lower)) if d == 1 else (0,b)
    order = sorted(range(left,right), key=lambda i: -s*(i in chosen))
    bill = [i for j,i in enumerate(order,left)
            if i in chosen or (i < a) != (j < a)]
    assert len(chosen) <= len(bill) <= 2*len(chosen)
    constraints = grid.rows[:]
    objective = [0]*(grid.n+len(bill))
    for k,y in rays:
        for j,v in grid.ray(k,y):
            objective[j] += v
    for i in chosen:
        k,y = upper[i]
        assert k == d
        for j,v in grid.side(k,s)+grid.ray(k,y,-1):
            objective[j] += v
    for j,i in enumerate(bill,grid.n):
        k,y = lower[i]
        # u <= min(0, outward reading minus outward macro reading)
        constraints += [grid.side(k,-s)+grid.ray(k,y,-1)+[(j,1)], [(j,1)]]
        objective[j] = -1
    x,y,v = zip(*[(i,j,t) for i,row in enumerate(constraints)
                  for j,t in row])
    matrix = coo_matrix((v,(x,y)),shape=(len(constraints),len(objective)))
    lp = linprog(np.array(objective), A_ub=matrix.tocsr(),
                 b_ub=np.zeros(len(constraints)), bounds=(None,None),
                 method='highs')
    assert lp.success
    residual = objective[:]
    for row,value in zip(constraints,lp.ineqlin.marginals):
        if not value:
            continue
        f = Fraction(float(value)).limit_denominator(10**6)
        assert f <= 0
        for j,w in row:
            residual[j] -= f*w
    assert not any(residual)
    return len(bill)-len(chosen)


def run():
    rng = Random(7856)
    count = splits = 0
    for size in (1,2,3):
        grid = Grid(size)
        for i in range(230):
            rays = (forces(size,rng) if i%2 else
                    tree(size,rng,1,i//2%2))
            r = rng.randrange(6)
            rays = [((k+r)%6,t) for k,t in rays]
            upper = sorted(((k,y) for k,y in rays if k in (1,2)),
                           key=lambda z: (-z[0],z[1]))
            for d in (1,2):
                active = [j for j,(k,_) in enumerate(upper) if k == d]
                if not active:
                    continue
                chosen = rng.sample(active,rng.randint(1,len(active)))
                add = certify(grid, rays, upper, d, chosen)
                count += 1
                splits += int(add > 0)
        print('through radius',size,':',count,'rational dual checks,',
              splits,'with extra charges')


if __name__ == '__main__':
    run()
