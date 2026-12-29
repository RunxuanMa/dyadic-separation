"""Exact margins and all diagonal paths in J120-directions-zh.md."""
from fractions import Fraction as R
from math import isqrt


L = R("9.643426471697023")
C, D, F, B = map(R, (".9935", ".8037", ".3985", "1.28"))
W = L-9*C
T, U, delta = W-F, W-C/2, C/2-F
low = (R(0), -delta)
high = (T, U)
alpha = R(".86602540")  # lower
s = 2*alpha
a = R(".86602541")  # upper


def margins():
    assert s*s < 3 < (2*a)**2
    assert 0 < W < 2*F < C and 0 < L-11*D < D
    assert 10*C > L and 12*D > L
    assert D < alpha and F < R(1, 2) and F*F+D*D < 1
    assert 3*(1-F*F) > (2*C-F)**2 and 2*C > F
    assert 1-D*D > (2*C-s*D)**2 and C > a*D
    assert alpha*B > C
    assert L-11*D < 2*(B-D)
    assert L-9*alpha*C+T/s < B+D
    assert 0 < delta and T == U+delta
    assert a*C-delta/(2*a) < D and a*C+delta/s < B
    assert L-10*alpha*C+2*U/s < B and 2*U > T
    assert C*C+D*D < F*F+B*B < R("1.341")**2 < 2
    # beta=6.5 degrees. Use pi/180 < 3.141593/180.
    z = R("6.5")*R("3.141593")/180
    co = 1-z*z/2
    si = z-z**3/6+z**5/120
    assert co > C and alpha*co-si/2 > D and co/2-a*si > F


def path(start, length, direction, turn=False):
    steps = [direction]*length
    if turn:
        assert length >= 2
        steps[1:] = [-direction]*(length-1)
    p = start
    for d in steps:
        p += d
        assert 0 <= p <= 19
    return p


def two_gaps():
    # j and j+1 occupy two successive gaps. The other two blocks
    # need not be in phase with one another.
    for j in range(10):
        for p in (0, 1):
            for q in (0, 1):
                for i in range(10):
                    left, right = 2*i+p, 2*i+q
                    if min(left, 19-left) >= j and min(right, 19-right) >= 9-j:
                        break
                else:
                    raise AssertionError((j, p, q))
                for step in (1, -1):
                    path(left, j, step)
                    path(right, 9-j, step)


def gap_cost(k, n, direction):
    # Return the constant part of the bound. The starting value
    # has coefficient -direction, even if the path turns.
    if 0 <= k+n*direction <= 19:
        end = path(k, n, direction)
        return high[end % 2] if direction == 1 else -low[end % 2]
    end = path(k, n, direction, True)
    if direction == 1:
        return 2*high[1-k % 2]-low[end % 2]
    return high[end % 2]-2*low[1-k % 2]


def single_gaps():
    for j in range(11):
        for i in range(10):
            k = 2*i+j % 2
            m = 2*i+1-j % 2
            if j in (0, 10):
                start = m if j == 0 else k
                end = path(start, 10, 1 if start <= 9 else -1)
                assert start % 2 == end % 2 and high[start % 2]-low[start % 2] == T
                continue
            sign = 1-2*(j % 2)
            first = gap_cost(k, j, sign)
            second = gap_cost(m, 10-j, -sign)
            assert first+second-delta <= 2*U


def positions():
    base = (L-11*alpha)/2+11*a*(1-C)
    for j in range(12):
        for k in range(j % 2, 20, 2):
            x = max(abs(k*(C-1)/2+v-(L-R("9.5"))/2)
                    for v in (low[j % 2], high[j % 2]))
            if j % 2 == 0:
                path(k, j, 1 if k <= 9 else -1)
                cost = T
            elif k >= j:
                path(k, j, -1)
                cost = U
            elif k+j <= 19:
                path(k, j, 1)
                path(k, j, -1, True)
                cost = T
            else:
                assert (k, j) == (9, 11)
                path(k, j, -1, True)
                turn = path(k, 10, 1)
                assert turn == 19 and path(turn, 1, -1) == 18
                cost = (T+2*U)/2
            y = base+cost/s
            assert x*x+y*y < R(".384")**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    margins()
    two_gaps()
    single_gaps()
    positions()
    print("All two-gap, one-gap and position paths verified. Radius below .384.")
