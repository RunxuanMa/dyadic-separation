"""Checks of the geometry and coefficients in ReturnRays and ReturnRanks.

The integer examples do not model the original global optimization.
"""
from itertools import product
from fractions import Fraction as R
from math import sqrt


def crossed():
    # Integers in rescaled coordinates. Keep d>R>2D and room at the wall.
    count = 0
    for D in (1, 2, 3):
        R0 = 2*D+1
        for d in range(R0+1, R0+5):
            wall = 12*d
            for velocity in (-1, 1):
                for i in range(R0+1, wall-d):
                    for j in range(i+1, wall-d+1):
                        low, high = ((j, i) if velocity == 1 else (i, j))
                        x = low-velocity*d
                        y = high+velocity*d
                        assert x > R0-d and y > R0-d
                        assert (abs(y-x) < 2*d) == (j-i < 4*d)
                        count += 1
            # Near the vertical wall, the middle straight segment fits
            # after reflection, even if one cut point is on the wall.
            a = R(2*D+d, 4)
            assert D < a < R(d, 2)
            for x in range(wall-5*d, wall+1):
                for y in range(max(wall-5*d, x-2*d+1), min(wall, x+2*d-1)+1):
                    z = 1 if y >= x else -1
                    t = y-2*a*z
                    c = (x+t)/2
                    assert abs(c-x) < d-a and abs(c+2*a*z-y) < d-a
                    assert abs(wall-abs(c-wall)-x) < d-a
                    assert abs(wall-abs(c+2*a*z-wall)-y) < d-a
    return count


def records():
    # Units are half-steps in x and row indices in y.
    # Right horizontal moves lower the rank by one.
    count = 0
    for words in product(((2, 0), (-2, 0), (1, 1), (-1, 1)), repeat=7):
        pos = [(0, 0)]
        hit = {0: 0}
        for dx, dy in words:
            x, y = pos[-1]
            pos.append((x+dx, y+dy))
            j = (y+dy-x-dx)//2
            if j not in hit:
                hit[j] = len(pos)-1
        x, y = pos[-1]
        rank = (y-x)//2
        for p in range(rank, 0):
            prev = (0, 0)
            for k in range(-1, p-1, -1):
                i = hit[k]
                u, v = pos[i-1]
                assert words[i-1] == (2, 0)
                assert u-prev[0] == v-prev[1] >= 0
                prev = pos[i]
            assert (y-2*p)-prev[0] == y-prev[1] >= 0
            count += 1
    return count


def slopes():
    s = sqrt(3)
    alpha = s/2
    for g in (1/10, 1/100, 1/1000):
        for du in (i/5 for i in range(-9, 10)):
            for sign in (-1, 1):
                dx = sign/2+g*du
                dy = sqrt(1-dx**2)
                dv = (dy-alpha)/g
                loss = -g*(du*du+dv*dv)/(2*alpha)
                delta_a = dv+du/s
                assert abs(delta_a - loss - (du/alpha if sign < 0 else 0)) < 1e-11
                if sign > 0:
                    assert abs(du**2+dv**2-(du/alpha)**2) < 16*g
                    assert abs(-delta_a*dy - g*(du**2+dv**2)/2) < 10*g*g
    assert abs(2/(2*alpha*alpha**2)-1/alpha**3) < 1e-14


if __name__ == "__main__":
    print(crossed(), "cross comparisons verified, including wall checks")
    print(records(), "first-descent rank routes verified")
    slopes()
    print("Unit slant formulas and turn signs verified")
