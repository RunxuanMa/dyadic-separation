"""Checks for FaceLines. The pressure propagation and existence of a
macroscopic side use analytic arguments, not this enumeration."""
from fractions import Fraction as F
from itertools import combinations_with_replacement


def arcs(n):
    # Rational parametric unit vectors with monotonically decreasing angles.
    ds = []
    for i in range(6, -7, -1):
        t = F(i, 20)
        ds.append(((1-t*t)/(1+t*t), 2*t/(1+t*t)))
    total = 0
    for seq in combinations_with_replacement(range(len(ds)), n):
        pairs = [ds[i] for i in seq]
        slope = lambda p: sum(v for u, v in p)/sum(u for u, v in p)
        left = slope(pairs[:2])
        right = slope(pairs[-2:])
        gap = max(abs(left), abs(right))
        center = pairs[2:-2]
        for u, v in center:
            assert right <= v/u <= left
            assert 1-u <= v*v <= gap*gap
        assert sum(1-u for u, v in center) <= len(center)*gap*gap
        total += 1
    return total


def pressure():
    # Write k_j for the positive horizontal flow, z_j=k_j*b_j/a_j.
    # Keep chains for which all the forces from off the chain have the
    # same sign. Verify telescoping and the two-end bound.
    from itertools import product
    n = 0
    slopes = [F(j, 12) for j in (4, 3, 1, 0, -1, -2, -3)]
    for k in product((1, 2, 3, 4), repeat=len(slopes)):
        z = [x*y for x, y in zip(k, slopes)]
        pushes = [x-y for x, y in zip(z, z[1:])]
        if min(pushes) < 0:
            continue
        assert sum(pushes) == z[0]-z[-1] <= 2*max(k)*max(map(abs, slopes))
        n += 1
    return n


def estimates():
    Z = -2
    H = F(1, 2)
    area = max(H, 1-H)
    assert area+Z == -F(3, 2)
    assert 1+Z == -1
    cross = (area+Z+1)/2
    assert cross == -F(1, 4)
    assert cross-1 == -F(5, 4)
    assert area+Z+F(5, 4) == -F(1, 4)
    assert (1-F(5,4))/2 == -F(1,8)
    assert 2**4*F(1, 2**16) < 1


if __name__ == "__main__":
    estimates()
    print("Pressure and oscillation exponents OK")
    print("Concave chains:", arcs(7))
    print("Nonnegative side reactions:", pressure())
