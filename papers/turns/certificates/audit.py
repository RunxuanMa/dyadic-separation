"""Finite regressions for Paper VII. Pure integer/rational arithmetic.

The diagonal comparisons below use s*v as the unit for vertical velocity.
They check the short bottom row, both actual endpoints, and the two-step
predecessor argument. They do not assume or test global optimality.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def first_row(a):
    # Lower bounds at a long row when the short row below has v=0
    # and long-row horizontal velocities vanish. Missing neighbors are omitted.
    return [-a[0], *(max(l, -r) for l, r in zip(a, a[1:])), a[-1]]


def propagate(row):
    return [max(row[j] for j in (i-1, i+1) if 0 <= j < len(row))
            for i in range(len(row))]


def bottom():
    # Falsifies the unqualified assertion of nonnegative vertical velocity.
    assert first_row((1, 1, 1)) == [-1, 1, 1, 1]
    assert first_row((-2, 1, 1)) == [2, -1, 1, 1]
    assert first_row((-1, -1, -1)) == [1, 1, 1, -1]
    count = 0
    for m in range(3, 8):
        for a in product(range(-2, 3), repeat=m):
            # Total negative variation is an upper bound for every backward drop.
            err = sum(max(l-r, 0) for l, r in zip(a, a[1:]))
            row = first_row(a)
            assert sum(v < -err for v in row) <= 1
            assert min(propagate(propagate(row))) >= -err
            for i, value in enumerate(a):
                j = i + (value >= 0)
                assert row[j] >= abs(value)
            count += 1
    # All possible exceptional positions through much wider strips.
    for m in range(3, 257):
        for i in range(m+1):
            back = {y for x in (i-1, i+1) if 0 <= x <= m
                    for y in (x-1, x+1) if 0 <= y <= m}
            assert len(back) >= 2
    print("Short bottom rows:", count, "patterns, widths 3..7.")
    print("Two distinct predecessors: every column at widths 3..256.")


def arithmetic():
    # floor(2m/sqrt(3)) and norm are exact.  The test interval is illustrative.
    m, q = 1, 0
    for _ in range(80):
        m, q = 2*m+3*q, m+2*q
        assert m*m - 3*q*q == 1
        assert isqrt(4*m*m//3) == 2*q
        # 1/2 < mg < 1 via m/(m+sqrt(3)q)
        assert 0 < 3*q*q < m*m
    print("Pell recurrence and strict margins:", 80, "positive solutions.")
    count = 0
    for length in (10, 15, 29, 53, 111, 204, 379):
        for start in range(1, 1500, 5):
            def hit(m):
                k = isqrt(4*m*m//3)
                # 0 < 2m/sqrt(3) - k <= 16/length
                return 3*k*k < 4*m*m and (4*m*m*length**2 <=
                                            3*(k*length+16)**2)
            assert any(hit(m) for m in range(start, start+length))
            count += 1
    print("Shifted grid blocks:", count)


def remaining_margins():
    T_bound = Q(288676, 10**6)
    assert 12*T_bound**2 > 1
    # min_r (1-2r)^2 - (T-r) occurs at 3/8.
    assert Q(7, 16) > T_bound
    assert Q(8, 100) + T_bound - Q(3, 100) < Q(34, 100) < Q(36, 100)
    # Slope of the projection cut, and its greatest abscissa.
    assert 3 * Q(13, 20)**2 > 1
    assert Q(1, 40) + Q(13, 20)*Q(51, 100) < Q(37, 100)
    # For z_L(h) = (m-sigma)^(-1)-m^(-1), sigma=E*g^2/2,
    # test the scale identity over rational inputs, including very small ones.
    for m in (5, 26, 109, 3299):
        for j in (1, 3, 14, 172):
            sigma = Q(1, m**2 * 2**j)
            h = 1/(m-sigma)-Q(1, m)
            assert h*m*(m-sigma) == sigma
    print("Front, cut and change-of-variable checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    bottom()
    arithmetic()
    remaining_margins()
