"""Finite checks for CommonLayers. No search for jumps or numerical premise."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def checks():
    assert Q(1, 6)-Q(5, 32) == Q(1, 96)
    assert {a for a in range(1, 5)
            if any((4*m*m-3*k*k-a) % 12 == 0
                   for m, k in product(range(12), repeat=2))} == {1, 4}
    count = 0
    for a in range(1, 61):
        for b in range(-90, 91):
            if 3*b*b >= 4*a*a:
                continue
            m, k = a, b
            norm = 4*a*a - 3*b*b
            for _ in range(10):
                x, y = 7*m+6*k, 8*m+7*k
                assert (7*x-6*y, 7*y-8*x) == (m, k)
                assert 4*x*x-3*y*y == norm
                m, k = x, y
            assert 0 < k and isqrt(3*k*k) < 2*m
            # g=norm/(2*(2m+sqrt(3)k)), so 0 < mg-norm/8=g^2/2.
            assert Q(norm, 4*m)**2/2 < Q(1, 10**13)
            count += 1
    print("integer orbit and inverse:", count)

    # Exact clipped Stieltjes accounting. Artificial endpoint atoms have
    # nothing to do with D(u+) and D(v). Each of four open pieces is affine.
    rates = (1, 2, 4, 11)
    lengths = (Q(1, 10), Q(1, 24), Q(1, 13), Q(1, 8))
    h = sum(lengths)
    theta = Q(3, 4)
    tested = 0
    for jumps in product((0, Q(1, 19), Q(1, 4), 1, 2), repeat=3):
        y = H = C = M = width = 0
        for i, (z, w) in enumerate(zip(rates, lengths)):
            dy = min(1, y+z*w)-min(1, y)
            C += dy
            M += dy*(h*z >= theta)
            width += Q(dy, z)
            y += z*w
            if i != 3:
                H += min(1, y+jumps[i])-min(1, y)
                y += jumps[i]
        assert y > 1 and H+C == 1
        assert width <= h and 0 <= C-M <= theta
        if H == 0:
            assert M >= 1-theta
        tested += 1
    print("open windows with clipped jumps:", tested)


if __name__ == "__main__":
    checks()
