"""Checks of RayWidth, RaySwitches and RayLabels, including the borderline logarithms."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re


def check_exponents(nu, zeta):
    assert 0 < nu <= F(3, 8)
    c = nu/3
    assert 0 <= zeta <= min(F(1, 200), nu/10)
    # Evaluate at a=m^(-c)*log^2, at the breakpoint and at constant width.
    # The intermediate exponents are affine.
    for z, short in [(c, True), (zeta, True), (zeta, False), (F(0), False)]:
        Z = [-nu-3*z, -2+4*z, -4] if short else [-nu, -2]
        B, R, D = zeta+2*z, 6*z, -1+4*z
        for i, value in enumerate(Z):
            assert B+value < 0
            if R+value == 0:
                assert short and z == c and i == 0
                # L a^-6 * M a^3 has log exponent -5.
                assert 1-6*2+3*2 == -5
            else:
                assert R+value < 0
            assert F(3, 4)+D+value < 0
        assert 1-z+2*D < 0
        assert B+D < 0
    if nu == F(3, 8):
        assert F(3, 4)-nu-3*c == 0
        assert 2-3*2 == -4
    for zz in (F(-3, 8), F(-3, 2), F(-4)):
        assert F(7, 8)+zz-F(3, 4) < 0


def check_labels():
    c, nu, high = F(1, 20), F(3, 8), F(1, 2)
    assert high - nu - 3*c == -F(1, 40)
    assert high - 2 + 4*c < 0
    assert F(1, 4) < high and 1-high == high and 8 > 1
    length, swing = 1-4*c, 2*c
    depth = 2*length-1
    assert depth > swing and length > 1-depth
    assert 1-2*c > high


def check_rotated():
    # Integer grid (i/2,alpha*j); 4*tangent, 4/sqrt(3)*normal.
    for i, j in product(range(-8, 9), repeat=2):
        if (i+j) % 2:
            continue
        assert (i+3*j) % 2 == 0
        assert (i-j) % 2 == 0
        for a, b in [(1, 1), (-1, 1), (2, 0), (-2, 0)]:
            d = (a+3*b, a-b)
            assert d[0]**2+3*d[1]**2 == 16
            if b == 1:
                assert d == ((4, 0) if a == 1 else (2, -2))
            if a == 2:
                assert d[1] == 2
        assert (i+3*j)**2 + 3*(i-j)**2 == 4*i*i + 12*j*j


def check_links():
    for name in ["RayWidth", "RaySwitches", "RayLabels"]:
        path = Path(__file__).resolve().parents[1]/"proofs"/(name+".md")
        content = path.read_text()
        assert content.count("$$") % 2 == 0
        for link in re.findall(r"\]\(([^)]+\.md)\)", content):
            assert (path.parent / link).is_file(), link


if __name__ == "__main__":
    check_labels()
    check_rotated()
    for i in range(1, 376):
        nu = F(i, 1000)
        for zeta in (F(0), min(F(1, 200), nu/10)):
            check_exponents(nu, zeta)
    check_links()
    print("RayWidth / RaySwitches / RayLabels OK. 750 rational exponent cases and grid identities.")
