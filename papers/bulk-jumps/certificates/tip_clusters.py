"""Exact checks for SmallClusters, ArcWork and TipClusters.

Uses SymPy only for polynomial algebra. These are regression tests of
the finite algebraic steps. They do not enumerate square maximizers.
"""
from fractions import Fraction as F
from itertools import product
import sympy as sp


def reduce_stationary(f, variables, t):
    """Rows of multiplication by f at stationary points of f+sum x^6/(6t)."""
    basis = list(product(range(5), repeat=len(variables)))
    index = {a: j for j, a in enumerate(basis)}
    derivatives = [sp.diff(f, x) for x in variables]
    result = []
    for a in basis:
        start = f * sp.prod(x**b for x, b in zip(variables, a))
        p = sp.Poly(start, *variables)
        row = [0] * len(basis)
        while p:
            exponents, coeff = p.terms()[0]
            term = coeff * sp.prod(x**b for x, b in zip(variables, exponents))
            new = p.as_expr() - term
            if max(exponents) < 5:
                row[index[exponents]] += coeff
            else:
                j = next(i for i, b in enumerate(exponents) if b >= 5)
                new -= sp.cancel(t * derivatives[j] * term / variables[j]**5)
            p = sp.Poly(new, *variables)
        result.append(row)
    return sp.Matrix(result)


def algebra():
    x, y, z, t = sp.symbols("x y z t")
    for f, minimum in [(x**4 - 4*x + 3, 0), ((2*x**2-1)**2 + 3, 3),
                       (11*x**4 + 7*x**2 + 9, 9)]:
        matrix = reduce_stationary(f, (x,), t)
        p = sp.Poly(matrix.charpoly(z).as_expr(), t).LC()
        assert p != 0 and p.subs(z, minimum) == 0

    # Coupled bivariate quartic. At t=1, (1,-1) is a stationary point
    # and the gradient of f does not vanish there.
    f = (x**2 + x*y + y**2 - 2)**2 + x-y + 3
    pair = {x: 1, y: -1}
    assert all((sp.diff(f, q)+q**5).subs(pair) == 0 for q in (x,y))
    matrix = reduce_stationary(f, (x,y), t).subs(t, 1)
    vec = sp.Matrix([(-1)**b for _, b in product(range(5), repeat=2)])
    assert matrix * vec == f.subs(pair) * vec
    print("stationary reduction: three leading coefficients and 25 coupled rows OK")


def lattice():
    def norm2(u):
        a,b = u
        return a*a + a*b + b*b

    def sub(v,w):
        return v[0]-w[0],v[1]-w[1]

    # Every pair of distinct lattice anchors at distance <=2, with
    # one anchor at the origin. Count their exact unit intersections.
    ball = [(a,b) for a,b in product(range(-3,4),repeat=2)
            if 0 < norm2((a,b)) <= 4]
    neighbors = [u for u in ball if norm2(u)==1]
    assert len(ball) == 18 and len(neighbors) == 6
    assert all(sum(norm2(sub(u,v))==1 for v in neighbors) ==
               (1 if norm2(u)==4 else 2) for u in ball)
    # Three anchors can pass all path-distance tests and have no
    # common point in their unit disks (side length 2).
    tri = [(0,0),(2,0),(0,2)]
    centroid = (F(2,3),F(2,3))
    assert all(norm2(sub(v,centroid)) == F(4,3) for v in tri)
    assert all(norm2(sub(v,w)) <= 4 for v in tri for w in tri)
    print("lattice: 18 two-anchor distances and three-anchor obstruction OK")


def powers():
    a, delta, nu, eta = map(F, (".01", ".05", ".165", ".001"))
    assert nu - delta - 7*a == F(".045")
    assert 5*a < 1 and 4*a < 1
    assert 1-4*a > delta
    assert 2*(2*a+eta) == F(".042")
    # Removal threshold cg/10 works even with a unit square in max norm.
    assert 2*F(3,5)+2*F(3,2) < 5
    # The two terms in the radial cut sum, up to the common M.
    for m in [2**k for k in range(1,81)]:
        n = m.bit_length()-1
        for a_inv in [1, 3, 10, 100]:
            levels = [F(2**j,m) for j in range(n+1)]
            total = sum((h + F(a_inv**2,m))/(m*h) for h in levels)
            assert total <= F(n+1+2*a_inv**2,m)
    print("rational powers and dyadic coarea sums OK")


if __name__ == "__main__":
    algebra()
    lattice()
    powers()
