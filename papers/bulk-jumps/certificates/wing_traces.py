"""Deterministic checks for WingTraces: displacement signs, wall, and constants.
No extrapolation to the measure limits is made here.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import re

def wall():
    cases = 0
    # Comparisons may have slack; put u=0 on long-row wall vertices.
    for u0, u1, u2, e1, e2 in product(range(4), range(-6, 7),
                                     range(4), range(4), range(4)):
        v0 = 0
        v1 = u0-u1+e1
        v2 = v1+u2-u1+e2
        assert v2-v0 >= -2*u1
        for sign in (1, -1):
            mid = sign*u1
            assert v1-v0 + sign*mid >= e1
            assert v2-v1 - sign*(0-mid) >= e2
        cases += 1
    return cases


def turns():
    cases = 0
    # Pure slant comparison. Use all left and right possibilities
    # for extremal horizontal shifts and signs at the two ports.
    for length in range(1, 41):
        for r, lo, hi, top, bot in product(range(length+1), (0, 1),
                                            (0, 1), (1, -1), (1, -1)):
            gamma = F(2*r-length, length)
            for c in (0, 1):
                v_change = -gamma*(hi-lo)-2
                assert v_change+top*(hi-c)-bot*(lo-c) >= -5
                v_wall = -gamma*(hi-lo)-6
                assert v_wall+top*hi-bot*lo >= -9
                cases += 1
    return cases


def signed_work():
    rng = Random(9339)
    for _ in range(5000):
        lo, hi = sorted([rng.randint(0, 120) for _ in range(2)])
        d = hi-lo
        j = rng.randint(d+1, d+130)
        q = F(rng.randint(1, 120), rng.randint(1, 60))
        z = F(rng.randint(1, j-d), 2)
        p = 2*q*z*z
        rho = p/(j-z) + F(rng.randint(0, 2), 4)
        for plus, minus, (u, v) in product((1, -1), (1, -1),
                                           ((lo, hi), (hi, lo))):
            c = F(lo+hi, 2)
            ratio = j+plus*(u-c)-minus*(v-c)
            assert ratio >= j-d
            assert rho*ratio-p >= z*p/(j-z)-d*rho


def links():
    path = Path(__file__).resolve().parents[1]/"proofs"/"WingTraces.md"
    content = path.read_text()
    assert content.count("$$") % 2 == 0
    for link in re.findall(r"\]\(([^)]+\.md)\)", content):
        assert (path.parent / link).is_file(), link


if __name__ == "__main__":
    a, b = wall(), turns()
    signed_work()
    links()
    print(f"WingTraces OK. {a} wall cases, {b} port cases, 5000 rational tests.")
