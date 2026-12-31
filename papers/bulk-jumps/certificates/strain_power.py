"""Exact checks on LinePower and StrainPower, no limiting assertion by sampling."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import re


def check_local():
    for j, d, z in product(range(1, 60), range(60), range(1, 30)):
        if 2*z > j-d:
            continue
        assert F(j-d, j-z) >= 1 + F(z-2*d, j)
    # H/(2J-H)^2 is convex. Check Jensen and the estimate with
    # conditional masses and directions of marked height excursions.
    rng = Random(7258)
    for _ in range(2400):
        j = rng.randint(1, 100)
        d = rng.randrange(j)
        rho = q = p = m = 0
        for _ in range(rng.randint(1, 12)):
            a = rng.randint(1, j-d)
            h = rng.randint(a, 2*j-a)
            r = F(rng.randrange(1, 10), rng.randrange(1, 10))
            rho += r
            q += r*F(h, a*a)
            p += r*F(h, 2)
            m += r*a
        assert 2*p <= q*(j-d)**2
        assert 2*q*(j-p/rho)**2 >= p and p/rho < j
        assert 2*p+m <= 2*j*rho


def check_sum():
    # Check the cubed form with arbitrary rational cell lengths,
    # q, J, d, z and forces at or above the lower limit.
    rng = Random(6007)
    for _ in range(1200):
        tot = rem = rhs = weight = 0
        for _ in range(14):
            w = F(rng.randint(1, 30), rng.randint(1, 50))
            j = rng.randint(2, 70)
            d = rng.randint(0, j-2)
            z = F(rng.randint(1, j-d), 2)
            q = F(rng.randint(1, 19), rng.randint(1, 15))
            p = 2*q*z*z
            rho = p/(j-z) + rng.randint(0, 5)
            tot += w*p
            rem += w*p*z/j
            rhs += w*((j-d)*rho + 2*d*p/j)
            weight += w*2*q*j*j
        assert tot**3 <= rem**2*weight
        assert tot+rem <= rhs


def check_links():
    for name in ["LinePower", "StrainPower"]:
        p = Path(__file__).resolve().parents[1]/"proofs"/(name+".md")
        data = p.read_text()
        assert data.count("$$") % 2 == 0
        for link in re.findall(r"\]\(([^)]+\.md)\)", data):
            assert (p.parent / link).is_file(), link


if __name__ == "__main__":
    check_local()
    check_sum()
    check_links()
    print("LinePower / StrainPower rational inequalities and links OK")
