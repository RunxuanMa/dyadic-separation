"""Checks for CentralChains.md, ExteriorRotation.md and WallChains.md (no Lean).

The path tests use finite configurations, not alleged global maximizers.
Run with python3 -I scripts/check_central_chains.py.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import dist, fsum
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).with_name("check_surface_exchange.py")))
root = previous["root"]
atan_reciprocal = previous["atan_reciprocal"]
check = previous["check"]


def geometry():
    pi = 16*atan_reciprocal(5)-4*atan_reciprocal(239)
    a = root(root(3)/2)
    lower = (20-16/a)/pi
    upper = (4000+2*a)/pi
    increase = (34-16/a-2*a)/pi
    check("lower squared radius", lower, ".8934", ".8935")
    check("upper squared radius", upper, "1273.83", "1273.84")
    check("squared increase", increase, "4.757", "4.758")
    assert lower.lo > F(".9")**2 and upper.hi < 36**2
    assert increase.lo > F("4.7") > 72*F(".06")
    assert (2*pi*36/512).hi < F(".45")
    displacement = F(".0005")
    assert (2*F(".0001")/a).hi < displacement
    assert F(".45")+displacement < F(".46")
    assert F(".46")/2 < F(".9")
    assert F("4.7")-F(".46")**2/4 > 72*F(".06")+F(".06")**2
    assert (2*pi*F(".06")).lo > 512*displacement
    # Bounds on zeta are independently checked in check_surface_exchange.py.
    assert F(".00507863969")-F(".005") > F(".00007")
    assert F(".003")+17*F(".0001") < F(".005")
    print("Radius, winding, path and threshold margins passed.")


def walls():
    pi = 16*atan_reciprocal(5)-4*atan_reciprocal(239)
    assert (pi/2*(pi/(4*root(2))-F(1, 6))).lo > F(".61")
    assert (pi/2*(pi/4-F(1, 3))).lo > F(".71")
    ell = 17-3/(2*root(root(3)/2))
    # Rational upper bound independently enclosed by check_surface_exchange.py.
    g3 = F(".134052498638")
    for k, width, restrict, margin in (
            (4, ".03", False, ".0013"), (1, ".10", False, ".0014"),
            (4, ".07", True, ".0022"), (1, ".25", True, ".0144")):
        c = F(".61") if k == 4 else F(".71")
        w = F(width)
        factor = 1-1/root(3) if restrict else 1
        rhs = factor*ell*k*w*w/2-4*w*g3/c
        assert rhs.lo > F(margin)
        print(f"{k} wall(s) width {width}   lower bound exceeds {margin}")
    # Test matching sign of the projection in the wall statistic.
    for axis, sign, direction in product((0, 1), (-1, 1), (-1, 1)):
        u = (sign*F(4, 5), direction*F(3, 5))
        nu = (sign, 0)
        if axis == 1:
            u, nu = u[::-1], nu[::-1]
        for omega in map(F, (-5, -1, 0, 1, 5)):
            step = add(u, mul(omega, normal(u)))
            v_i = mul(-1, step)
            assert -dot(nu, v_i) == dot(nu, u)+omega*dot(nu, normal(u))
    print("Wall derivative signs passed.")


def add(x, y):
    return tuple(i+j for i, j in zip(x, y))


def mul(c, x):
    return tuple(c*i for i in x)


def dot(x, y):
    return sum(i*j for i, j in zip(x, y))


def normal(u):
    return -u[1], u[0]


def zigzag(axis, side):
    """Four active links, nonzero angular rates, both axes and reflections."""
    def swap(x):
        return x if axis == 0 else x[::-1]

    t = F(5, 16)
    x = [swap((F(-1, 2), F(0)))]
    v = [(F(0), F(0))]
    projection = []
    cross = []
    for j in range(4):
        s = side*(-1)**j
        u = swap((F(4, 5), F(3*s, 5)))
        omega = (-1)**axis*F(4*s, 3)
        assert dot(u, u) == 1
        x.append(add(x[-1], mul(t, u)))
        step = add(u, mul(omega, normal(u)))
        assert dot(u, step) == 1
        v.append(add(v[-1], step))
        projection.append(t*u[axis])
        cross.append((-1)**(axis+1)*t*u[1-axis]*omega)
    assert x[-1] == swap((F(1, 2), F(0)))
    assert all(abs(q) <= F(1, 2) for pt in x for q in pt)
    for i, j in combinations(range(5), 2):
        d = add(x[i], mul(-1, x[j]))
        assert (dot(d, d) == t*t) if j-i == 1 else (dot(d, d) > t*t)
    assert v[-1] == (0, 0)
    assert sum(projection) == 1 and sum(cross) == -1
    # Negative sink at site 1, positive source at site 3.
    # Each path has one wall terminal. The other two links stay unselected.
    for sink, edge, weight in [(1, 0, F(-7, 13)), (3, 3, F(11, 17))]:
        assert x[sink][axis]*weight > 0
        direct = -t*weight*v[sink][axis]
        projected = abs(weight)*(F(1, 2)-abs(x[sink][axis])+cross[edge])
        assert direct == projected


def check_links():
    trials = 0
    for axis, sign in product([0, 1], [-1, 1]):
        zigzag(axis, sign)
    # Unit vectors with rational slopes. The sign of each projection matters.
    fractions = [F(k, 4) for k in range(5)]
    for m in range(-6, 7):
        u = (F(1-m*m, 1+m*m), F(2*m, 1+m*m))
        assert dot(u, u) == 1
        for c, d in product(fractions, repeat=2):
            b = (c-d)*u[0]*u[1]
            assert b*b <= (1-c)*u[0]**2+(1-d)*u[1]**2
            assert abs(b) <= (1-c)*abs(u[0])+(1-d)*abs(u[1])
            for w in map(F, [-11, -1, 0, 1, 11]):
                eta = abs(2*u[0]*u[1]*w)
                du = mul(w, normal(u))
                assert eta == abs(2*u[0]*du[0])
                assert 2*(d-c)*u[0]*u[1]*w-1 <= max(0, eta-1)
                assert c*u[0]*du[0]+d*u[1]*du[1] == (d-c)*u[0]*u[1]*w
                trials += 1
    print(f"Four zigzags and {trials} rational projection tests passed.")


def check_transport():
    # A common point, a moved point, a reflection and a relabelling.
    x = [(0.0, .4), (-.5, -.5), (.35, .3), (.2, -.4), (.4, .05)]
    y = [(-.5, -.5), (-.1, .25), (.2, -.4), (.4, .05), (.3, .1)]
    n = len(x)

    def energy(points):
        return fsum(dist(a, b) for a, b in combinations(points, 2))

    def potential(point):
        return fsum(dist(point, q) for q in x+y)/(2*n)

    difference = energy(y)-energy(x)
    transport = n*fsum(potential(b)-potential(a) for a, b in zip(x, y))
    assert abs(difference-transport) < 1e-13
    assert abs(energy([(-b, a) for a, b in reversed(y)])-energy(y)) < 1e-13
    print("Energy polarization and symmetry checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use standard Python without -O.")
    geometry()
    walls()
    check_links()
    check_transport()
