"""Exact finite checks for CyclicCone and SmoothedWork.  No solver needed."""
from collections import Counter
from fractions import Fraction as Q


def add_value(coefficients, pos, value):
    coefficients[pos] += value
    if not coefficients[pos]:
        del coefficients[pos]


def check_words(last):
    total = 0
    for h in range(1, last + 1):
        for r in range(h + 1):
            l = h - r
            w = (1,) * r + (-1,) * l
            got, wanted = Counter(), Counter()
            for start in range(h):
                x = 0  # twice horizontal position
                for j, sign in enumerate(w[start:] + w[:start]):
                    add_value(got, (j, x), -sign)
                    x += sign
                    add_value(got, (j + 1, x), sign)
                assert x == r - l
            add_value(wanted, (0, 0), l - r)
            add_value(wanted, (h, r - l), r - l)
            for i in range(1, h):
                right = 2 * min(i, r) - i
                left = 2 * max(0, i - l) - i
                assert -i <= left <= right <= i
                add_value(wanted, (i, right), 2)
                add_value(wanted, (i, left), -2)
                # Outward shift for a large positive U, or its reflection.
                L = 16 * h
                for side in (1, -1):
                    turn = right if side == 1 else left
                    for shift in (side * (L // 2), side * L):
                        middle = 2 * shift - side * i
                        end = middle + side * (h - i)
                        assert 0 <= side * (middle - turn) <= 4 * L
                        error = end - (2 * shift + r - l)
                        assert not (error % 2) and abs(error) <= 2 * h
                        assert abs(end) <= 2 * L + 2 * h
            assert got == wanted, (h, r, got, wanted)
            total += 1
    print("cyclic coefficients, reflection and shifts:", total)


def check_exponents():
    # Maxima of affine powers are attained at endpoints.
    for z in (Q(1, 6), Q(1, 4)):
        R, r, A = 1-z, -z, -1+2*z
        Z = -2*z-Q(1, 6)+Q(1, 200)
        T = -1+3*z+Q(1, 200)
        L, D = Q(38, 100), Q(10, 100)
        cut, heavy = Q(1, 100), Q(26, 100)
        N = -Z-cut
        costs = [Z+A, Z+T-D, Z+N-1, R+2*A-2*L]
        for rho in (L+2*A, D+A-L):
            costs.append(Z+heavy+rho)
            costs.extend(-heavy+rho+D+v for v in (r, T))
        costs.append(A-70*cut)
        # Small rows. The exceptional count comes from the weak L1 bound.
        lam = -1+z/2-cut
        assert lam > -1
        costs.extend([Z+A, 2*A-R, R+2*lam, -1+T-lam+cut+Z])
        assert max(costs) < -1-Q(1, 200)
        assert ((R > L > D > 0) and T < 0)
        print("z =", z, "worst exponent after dividing by Y =", max(costs))


if __name__ == "__main__":
    check_words(64)
    check_exponents()
