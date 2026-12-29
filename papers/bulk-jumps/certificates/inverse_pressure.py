"""Exact local checks of InversePressure and TransverseFlow on a five-site arch.

The four corners are pinned by their two walls. The fifth point is at unit
distance from both bottom corners. Only local optimality is used in this test.
"""
from itertools import combinations
from sympy import Matrix, Rational, diff, sqrt, expand, radsimp, symbols


def simplify(expr):
    return expand(radsimp(expand(expr)))


def check(m, g, width):
    ell = symbols("ell", positive=True)
    height = sqrt(1-ell**2/4)
    n = 5
    points = [Matrix(p) for p in ((0, 0), (ell, 0), (0, ell), (ell, ell),
                                   (ell/2, height))]
    pairs = list(combinations(range(n), 2))
    total = (4+2*sqrt(2))*ell + 2 + 2*sqrt(ell**2/4+(ell-height)**2)
    z = -total/(m*n)
    dE = -g**2/2
    U = diff(z, ell)*dE

    def eval_at(expr):
        return simplify(expr.subs(ell, width))

    def dot(expr):
        return eval_at(diff(expr, ell)/diff(z, ell))

    position = [p.applyfunc(eval_at) for p in points]
    velocity = [p.applyfunc(dot) for p in points]
    length = {}
    body = [Matrix([0, 0]) for _ in points]
    for i, j in pairs:
        v = position[j] - position[i]
        distance = sqrt(v.dot(v))
        length[i, j] = distance
        body[j] += v/(distance*n**2)
        body[i] -= v/(distance*n**2)
    assert simplify(sum(length.values()) - eval_at(total)) == 0
    assert all(x >= 1 for x in length.values())
    assert {e for e in pairs if length[e] == 1} == {(0, 4), (1, 4)}
    load = simplify(-body[4][1]/(2*eval_at(height)))
    assert load > 0
    walls = [p.copy() for p in body]
    for i in (0, 1):
        force = load*(position[4]-position[i])
        walls[i] -= force
        walls[4] += force
    assert walls[4].applyfunc(simplify).is_zero_matrix
    for i in range(4):
        assert (-1)**(i+1)*walls[i][0] > 0 and (-1)**(i//2+1)*walls[i][1] > 0
    B = simplify(walls[1][0]+walls[3][0]+walls[2][1]+walls[3][1])
    assert simplify(eval_at(U) - n*g**2*B/(2*m)) == 0
    T = dot(1/U)
    lin = {}
    unit = {}
    for i, j in pairs:
        d = (position[j] - position[i])/length[i, j]
        unit[i, j] = d
        dv = velocity[j] - velocity[i]
        lin[i, j] = simplify(d[0]*dv[1]-d[1]*dv[0])
    for with_hessian in (False, True):
        weights = {}
        for e in pairs:
            a = load if length[e] == 1 else 0
            if with_hessian:
                a += 1/(length[e]*n**2)
            weights[e] = simplify(a/B)
        norm = simplify(sum(weights[e]*lin[e]**2 for e in pairs))
        if with_hessian:
            assert simplify(2*norm/g**2-T) == 0
        # Candidate dual solution. Check the two force equations at the
        # unpinned site, then the wall sum without using a score derivative.
        flows = [Matrix([0, 0]) for _ in points]
        cost = 0
        for i, j in pairs:
            d = unit[i, j]
            a = weights[i, j]
            if a == 0:
                continue
            r = simplify(-m*a*lin[i, j]/(n*norm))
            force = r*Matrix([-d[1], d[0]])
            flows[j] += force
            flows[i] -= force
            cost += simplify(r**2/a)
        c = Matrix.hstack(unit[0, 4], unit[1, 4]).inv()*(-flows[4])
        for i in (0, 1):
            flows[i] -= c[i]*unit[i, 4]
            flows[4] += c[i]*unit[i, 4]
        assert flows[4].applyfunc(simplify).is_zero_matrix
        assert simplify(flows[1][0]+flows[3][0]+flows[2][1]+flows[3][1]-B) == 0
        if with_hessian:
            assert simplify(cost*T-2*m**2/(n**2*g**2)) == 0
        else:
            # Only the bottom chord can transmit wall force.
            assert simplify(cost-2*B**3*eval_at(height)**2/load) == 0


if __name__ == "__main__":
    for d, g in [(Rational(8, 5), Rational(1, 2)),
                 (Rational(24, 13), Rational(2, 5)),
                 (Rational(198, 101), Rational(1, 4))]:
        check(Rational(2), g, d)
    print("3 exact arch checks, with and without the score Hessian")
