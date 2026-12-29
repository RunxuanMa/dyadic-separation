"""Exact small checks for HexPins and NoShortcut.  Python >= 3.10."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def h(x):
    i, j = x
    return i, j, -i-j


def length_sq(x):
    i, j = x
    return i*i+i*j+j*j


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def norm(x):
    return max(map(abs, h(x)))


def cells(x):
    i, j = x
    a = add(x, (1, 0))
    b = add(x, (0, 1))
    return (x, a, b), (b, a, (i+1, j+1))


def check_perimeter(faces, values):
    # Compute (weighted) perimeters from the individual edges and projection
    # integrals from the unit intervals, even for disconnected superlevels.
    tv = 0
    jumps = defaultdict(int)
    intervals = [defaultdict(int) for _ in range(3)]
    for tri, q in zip(faces, values):
        for x, y in zip(tri, tri[1:]+tri[:1]):
            jumps[tuple(sorted([x, y]))] += q if x < y else -q
        for a, I in enumerate(intervals):
            w = [h(x)[a] for x in tri]
            for t in range(min(w), max(w)):
                I[t] = max(I[t], q)
    for (x, y), f in jumps.items():
        tv += norm(sub(x, y))*abs(f)
    mass = [sum(w.values()) for w in intervals]
    assert 2*max(mass) <= tv and sum(mass) <= tv
    # Normalize edge variation to two. q_i is constant on each lattice
    # interval, so compute the two strict bounds without approximations.
    if tv:
        A = [sum(Q(2*r, tv+2*r) for r in w.values()) for w in intervals]
        assert max(A) < 1 and sum(A) < 2


def main():
    assert 12**2 < 3*7**2
    assert length_sq((3, 5)) == 7**2 and norm((3, 5)) == 8
    for x in product(range(-23, 24), repeat=2):
        assert length_sq(x) <= norm(x)**2
        assert 3*norm(x)**2 <= 4*length_sq(x)
        assert sum(map(abs, h(x))) == 2*norm(x)
    shapes = []
    for p, q in [((1, 0), (0, 1)), ((3, -2), (1, 2)), ((2, 1), (-2, 3))]:
        def image(x):
            return tuple(x[0]*u+x[1]*v for u, v in zip(p, q))
        shapes.append([tuple(map(image, tri)) for x in product(range(2), repeat=2)
                       for tri in cells(x)])
    n = 0
    for shape in shapes:
        for values in product(range(3), repeat=len(shape)):
            check_perimeter(shape, values)
            n += 1
    print("hexagonal integer vectors", 47**2, "projection tests", n)


if __name__ == "__main__":
    main()
