"""Regression checks for StripRank. Force remainder tested in a rotated frame."""
from fractions import Fraction as Q
from itertools import product
from math import hypot, sqrt


def counts():
    trials = 0
    for n in range(2, 11):
        for double in product((0, 1), repeat=n-1):
            occupied = {v for i, d in enumerate(double) if d for v in (i, i+1)}
            r = sum(a and (not i or not double[i-1]) for i, a in enumerate(double))
            assert len(occupied) == sum(double)+r
            blocks = [i for i in range(n-3) if all(double[i:i+3])]
            assert len(blocks) >= sum(double)-2*r
            # Enumerate missing upper contacts for every strip of double cells.
            pairs = [i for i in range(n-2) if all(double[i:i+2])]
            for bits in product((0, 1), repeat=len(pairs)):
                missing = {i for i, b in zip(pairs, bits) if b}
                good = [i for i in blocks if {i, i+1}.isdisjoint(missing)]
                assert len(good) >= sum(double)-2*r-2*len(missing)
                for j in range(n):
                    assert sum(i+1 <= j <= i+2 for i in good) <= 2
                    assert sum(j == i+1 for i in good) <= 1
                trials += 1
    return trials


def boundaries():
    # Check one admissible finite choice using rational sqrt(3) enclosures.
    s0, s1 = Q(173205, 100000), Q(173206, 100000)
    assert s0*s0 < 3 < s1*s1
    delta, beta, gamma = Q(1, 5), Q(3, 10), Q(7, 20)
    assert 0 < delta < beta < gamma < (s0-1)/2
    d0 = Q(3, 5)
    assert (s1/2+delta-beta)**2 + d0*d0 < 1 and 2*d0 > 1
    assert gamma-s0/2 < -delta and s0-gamma > 1
    assert Q(1, 4)+(s1/2-beta)**2 < 1
    # Tilted unit steps of the middle triangle have a strictly positive
    # vertical margin on both sides in the limit.
    assert beta+s0 > s1+delta and gamma-s0/2 < -delta
    return (1-1/(2*d0))/6


def far():
    # U=(0,0), n_0=(0,1), P,Q=(+-1/2,-alpha). Each far derivative
    # may have either sign. Verify the pointwise O(radius^-2) bound.
    alpha = sqrt(3)/2
    trials = neg = 0
    for x, y in product(range(-70, 71), repeat=2):
        radius = hypot(x, y)
        if radius <= 3:
            continue
        exact = (-y/radius +
                 (y+alpha)*sum(1/hypot(x+a, y+alpha) for a in (-.5, .5))/2)
        approx = alpha*x*x/radius**3
        assert abs(exact-approx)*radius**2 < 2
        neg += exact < 0
        trials += 1
    assert 0 < neg < trials
    return trials, neg


if __name__ == "__main__":
    print("double cells with missing upper contacts", counts())
    print("sample coefficient", boundaries())
    print("far sites / negative terms", far())
