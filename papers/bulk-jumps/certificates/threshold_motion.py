"""Exact checks of the two-sided join constants and the sequence argument."""
from fractions import Fraction as F
from itertools import product


def joins():
    count = 0
    for d in map(lambda k: F(k, 64), range(1, 65)):
        for old, sign in product(range(10, 21), (-1, 1)):
            # Units of rho. R = 0, R_target = signed difference.
            shift = sign * (1-d)
            end = min(0, shift)-2
            assert shift - 1 - end >= 1
            assert end <= -2
            prefix = 2*(old*d-end)
            assert 4 <= prefix <= 46
            assert F(1, 200)*100**2/2 > F(131, 200)
            assert 3*F(59, 100)*F(51, 100) < F(91, 100)
            assert F(91, 100) + F(204, 10**5) < F(92, 100)
            count += 1
    return count


def samples():
    # Test integer first crossings without assuming monotonicity.
    count = 0
    for increments in product((-2, -1, 0, 1, 2), repeat=7):
        y = [0]
        for d in increments:
            y.append(y[-1]+d)
        if y[-1] < 1:
            continue
        for t in range(y[-1]):
            q = 2*t+1
            i = next(i for i, v in enumerate(y) if 2*v >= q)
            assert 0 < 2*y[i]-q < 4
            assert 2*y[i-1] < q
            count += 1
    return count


if __name__ == "__main__":
    print("join and prefix cases", joins())
    print("non-monotone first crossing tests", samples())
