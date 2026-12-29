"""Replay the finite angle and charging checks in papers/paths/OneFlip.md."""
from fractions import Fraction as F
from itertools import combinations, product

from square_torus import root


def det(a, b, c):
    return sum(a[j]*(b[j-2]*c[j-1]-b[j-1]*c[j-2]) for j in range(3))


def vertices():
    """Feasible vertices by the supporting planes, including fractional ones."""
    planes = []
    for j, t in product(range(3), range(1, 5)):
        planes.append((tuple(int(i == j) for i in range(3)), t))
    planes += [((1, -1, 0), 0), ((0, 1, -1), 0), ((1, 1, -1), 0)]
    out = set()
    for rows in combinations(planes, 3):
        a, b = zip(*rows)
        x, y, z = zip(*a)
        d = det(x, y, z)
        if not d:
            continue
        u, v, w = F(det(b, y, z), d), F(det(x, b, z), d), F(det(x, y, b), d)
        if 1 <= u <= v <= w <= min(u+v, 4) and w >= 2:
            out.add((u, v, w))
    return sorted(out)


def g(z):
    return F('.035')*min(z-1, 2)


def check():
    alpha = root(F(3, 4), True)
    corners = vertices()
    assert len(corners) == 17
    gap = F(1)
    for x, y, z in corners:
        area = root(4*x*y-(x+y-z)**2)/4
        assert area >= F(1, 2)
        t = sum(min(max(a-2, 0), 1) for a in (x, y, z))
        w = area-alpha/2-t/8
        lower = max(F(1, 16)+F('.24')*(area-F(1, 2)), F(int(y >= 2), 8),
                    F(1, 16)+g(x)+g(y), F(1, 32)+g(x)+g(z), g(y)+g(z))
        gap = min(gap, w-lower)
    assert gap > F('.00073')
    print("vertices", len(corners), "minimum surplus x10^7", gap*10**7//1)
    assert 3/(4*F('3.14')) < F('.24')
    assert (1-alpha)*2 > F(1, 4)
    assert F(3, 4) > 32*F('.15')**2
    assert F(3, 32)+2*g(4) < F(1, 4)
    assert (1-alpha)/2 > F(1, 16)
    assert g(F('2.75')) < F(1, 16) and F('.75')/8 > g(4)
    assert 2*alpha/(16*F('3.14')) < g(2)
    assert F(1, 16) < g(3)
    assert alpha*F('21.48')**2/418 < 1
    assert F('.0164') + 14*F('.012') < F(1, 4)
    print("local charges, flipped trace and row allowance verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
