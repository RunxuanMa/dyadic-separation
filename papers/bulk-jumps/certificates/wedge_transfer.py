"""Exact checks for the wedge and interpolation parts of WedgeTransfer.

This tests local stencils and powers. It does not test the score limits,
the geometric input or existence of any real optimizer.
"""
from fractions import Fraction as F
from itertools import product


def exponents():
    # Upper endpoints. eta is bounded by both 1/1000 and (1-6 gamma)/10.
    for a in (F(1, 10), F(99, 600), F(1, 6)):
        eta = min(F(1, 1000), (1 - 6*a)/10)
        assert 3*(a+eta) < 1                         # disk counting
        assert 4*a+2*eta < 2                         # moving Hessian layer
        assert eta+6*a <= 1 and ((eta+6*a == 1) == (a == F(1, 6)))
        assert F(484, 1000)+3*a < 1                 # end rows
        assert F(284, 1000)+2*a < 1                 # lost time
        assert F(196, 1000) > a
        assert 2*eta+a < 1
    assert 3*F(59, 100)*F(51, 100) < F(91, 100)
    assert F(91, 100)+F(204, 100000) < F(92, 100)
    assert F(92, 100)+2*F(3, 100) < 1
    # A single admissible tuple for all of the strict inequalities.
    a, k, r, v, eta = map(F, (".165", ".163", ".161", ".159", ".00001"))
    assert 1-6*a > 10*eta and a-k > 10*eta
    assert a > k > r > v > F(5, 32)


def mesh():
    # Doubled sublattice reflections, including points *between* wall vertices.
    edges = 0
    for m, residue, i, j in product((13, 14), range(4), range(-10, 40, 2), range(8)):
        if (i+j) % 4 != residue:
            continue
        for image in (i, -i, 4*m-i):
            assert (image+j) % 4 == residue
        for dx, dy in ((-1, 1), (1, 1), (2, 0)):
            for wall in (0, 2*m):
                if (i-wall)*(i+2*dx-wall) < 0:
                    assert i+dx == wall
                assert (i+2*dx+j+2*dy) % 4 == residue
            edges += 1
    return edges


def cones():
    # Quarter steps. Arbitrary offsets of the cone radius, switching time,
    # x-grid and row grid. A collar of width two at a deleted rectangle.
    cases = 0
    for offset, level, xi0, w0 in product(range(4), repeat=4):
        q = 16+level
        L = q+40+offset

        def sample(x, w):
            if abs(w) <= q+8 and abs(x) <= L-q+8:
                return None
            if abs(w) < q:
                return 0, int(x >= 0)
            h = L-abs(w)
            return (1 if w <= -q else -1)*int(abs(x) <= h), int(x >= -h)

        for x, w in product(range(-64+xi0, 65, 4), range(-40+w0, 40, 4)):
            s = sample(x, w)
            if s is None:
                continue
            for dx, dw in ((4, 4), (-4, 4), (8, 0)):
                t = sample(x+dx, w+dw)
                if t is None:
                    continue
                if dw:
                    assert t[0]-s[0] >= int(s[1] != t[1])
                if s[1] != t[1]:
                    assert abs(t[0]-s[0]) == 1
                cases += 1
    return cases


def crossing():
    # Certified bound on the cost c of one adverse crossing.
    # Take rational unit slopes and verify separation *without* square roots.
    checks = 0
    for k, lam, d in product(range(-18, 19), (F(1, 10**7), F(1, 1000)), range(-20, 21)):
        z = F(k, 10000)
        y, h = 2*z/(1+z*z), 2*z*z/(1+z*z)
        assert (1-h)**2+y*y == 1
        b = 1-lam
        change = lam*F(d, 1000)
        y1 = b*y+change
        c0 = b*lam*h*(1+2*h)
        # The coefficient 2 bounds |H'(b y)|/|y|.
        c = c0+2*abs(y*change)
        assert (1-b*h+c)**2+y1*y1 >= 1
        assert c0 <= F(1001, 1000)*lam*y*y/2
        assert b*h-c >= (1-3*lam)*h-2*abs(y*change)
        # When restoring the entire amplitude, zero cost is feasible.
        assert (1-b*h)**2+y*y >= 1
        checks += 1
    return checks


if __name__ == "__main__":
    exponents()
    print("doubled mesh edges", mesh())
    print("cone steps", cones())
    print("signed crossings", crossing())
