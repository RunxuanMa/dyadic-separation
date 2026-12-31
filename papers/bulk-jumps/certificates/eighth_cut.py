"""Rational endpoint audit of EighthCut. This does not test the geometric lemmas."""
from fractions import Fraction as Q


def audit(t, gap):
    k = t / 10
    cut = Q(1, 8) - gap
    switch = (cut + t / 2) / 2
    outer = Q(1, 16)
    assert t <= switch <= outer <= cut < Q(1, 7)
    # All displayed tests are affine on each of the three closed pieces.
    for left, right, btype, s in [(t, switch, 0, 0), (switch, outer, 1, 0),
                                  (outer, cut, 1, 1)]:
        for z in (left, right):
            w = cut if btype else 2 * z - t / 2
            u = w - z
            assert 0 <= u <= z - t / 2 and w <= cut
            assert -1 + 6*z + 2*k < 0
            assert 5*z + u < 1 and 7*w < 1
            assert 2*k + 2*z <= 8*z  # stronger than sigma B <= A^2
            assert 4*z - w >= 0 and 6*z + 2*k < 1
            assert -1 + 5*w < 0
            if not s:
                assert 9*z + u < 1
                direct = [-1 + 6*z]
            else:
                direct = [-Q(3, 4) + 2*z, -1 + 3*z + u,
                          -1 + 3*z, -2 + 12*z,
                          -1 + 4*z + u, -1 - 2*z + u,
                          -1 + 4*z]
            for d in direct:
                assert d - w - 2*z <= -Q(7, 8) + gap
                assert d + 4*w <= -4*gap
            l1 = -2 + 4*z + u
            p1 = -2 + 7*z + 3*u
            assert l1 - w - 2*z == -2 + z
            assert max(l1 + 4*w, p1) <= -2 + 8*cut
            assert l1 - w - 2*z + Q(7, 8) <= -1
    assert -Q(1, 2) + 4*cut == -4*gap
    assert -Q(1, 2) - 3*cut == -Q(7, 8) + 3*gap


for zeta, gap in [(Q(0), Q(0)), (Q(0), Q(1, 100)), (Q(1, 1000), Q(1, 100))]:
    audit(zeta, gap)
print("EighthCut: exact affine tests at parameter triangle vertices and all scale endpoints passed")
