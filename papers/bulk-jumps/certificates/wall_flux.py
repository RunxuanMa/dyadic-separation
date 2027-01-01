"""Exact finite signs at the unfolded wall and at tilted cuts.

This uses only half-lattice vertices and integer functionals.  A path
projects onto H, A and B in units of sqrt(3)/2.  It never assumes a
separation inequality on the missing mirror edge of a short row.
The limiting arguments in WallFlux and WingAtoms are analytic.
"""
from collections import Counter
from itertools import combinations_with_replacement, product

H, A, B = (2, 0), (1, 1), (-1, 1)


def add(row, p, direction, sign):
    for j, c in enumerate(direction):
        row[p, j] += sign*c


def path(p, direction, count, row):
    i, j = p
    assert i >= 0 and (i+j) % 2 == 0 and count >= 0
    add(row, p, direction, -1)
    i += direction[0]*count
    j += direction[1]*count
    assert i >= 0 and (i+j) % 2 == 0
    add(row, (i, j), direction, 1)
    return i, j


def wall_checks():
    count = 0
    for p, q, j, k in product(range(-4, 5), range(64, 97),
                              range(16, 33), (129, 200)):
        if (p-j) % 2:
            continue
        wall, lower = (0, j-p), (p+j+k, j-p-k)
        upper = (p+q, q-p)
        row = Counter()
        add(row, wall, H, 1)
        z = path(wall, H, (p+j)//2, row)
        assert path(lower, B, k, row) == z
        assert path(z, A, q-j, row) == upper
        add(row, lower, B, 1)
        add(row, upper, A, -1)
        assert not any(row.values())
        count += 1
    return count


def clipping():
    count = 0
    for m, ca, cb in product(range(4), range(-2, 3), range(-2, 3)):
        if ca < cb:
            continue
        for outgoing in combinations_with_replacement(range(cb, 4), 3):
            for incoming in combinations_with_replacement(range(-3, 4), 3):
                fh = sum(incoming)-sum(outgoing)
                for threshold in (0, 1, 3):
                    gain = (fh-m*threshold
                            +sum(max(0, z-ca) for z in outgoing)
                            -sum(max(0, z-cb) for z in incoming))
                    assert gain <= -m*threshold
                    count += 1
    return count


def tilted():
    # 2 dx, 2 dw coordinates in units of the grid scale.
    count = 0
    for aperture in range(1, 10):
        a = 12*aperture
        for t in range(-aperture, 0):
            for x in range(-a-t, a+t+1):
                r = x-t
                assert -a-2*t <= r <= a
                assert -a-aperture < r-aperture <= a-aperture
                assert (x+A[0])-(t+A[1]) == r
                assert (x+H[0])-(t+H[1]) > r
                assert (x+A[0])+(t+A[1]) == x+t+2
                assert (x+H[0])+(t+H[1]) == x+t+2
                count += 1
    return count


if __name__ == '__main__':
    print('wall paths', wall_checks(), 'clippings', clipping(),
          'tilted points', tilted())
