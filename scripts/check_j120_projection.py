"""Exact certificates for J120-small-spacing-zh.md.

Run with python3 scripts/check_j120_projection.py.  No packages needed.
The reference masses are stored doubled, all distances use integer roots.
"""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt

assert __debug__
Q = 10**9
N = 120


def sq(x, y):
    return (x[0]-y[0])**2 + (x[1]-y[1])**2


def roots(d):
    z = isqrt(Q*Q*d)
    assert z*z <= Q*Q*d < (z+1)**2
    return z, z + (z*z != Q*Q*d)


def ref(m):
    corners = (N-2*(m-1))//2
    assert corners > 0
    grid = list(product(range(m+1), repeat=2))
    w = {}
    for x, y in grid:
        sides = (x in (0, m)) + (y in (0, m))
        if sides:
            w[x, y] = corners if sides == 2 else 1
    assert sum(w.values()) == 2*N
    assert all(sum(a for p, a in w.items() if p[axis] == i) == 2
               for axis in (0, 1) for i in range(1, m))
    # lo,hi enclose 2*m*Q times the true potential.
    tab = [roots(d) for d in range(2*m*m+1)]
    lo, hi = {}, {}
    for z in grid:
        lo[z] = sum(a*tab[sq(p, z)][0] for p, a in w.items())
        hi[z] = sum(a*tab[sq(p, z)][1] for p, a in w.items())
    # Equality on the four edges follows by symmetry. Include the other
    # two boundary tests here too, using the one-dimensional deficits.
    gap = min(lo[i, 0]+lo[0, j]-hi[i, j]-hi[0, 0]
              for i in range(1, m) for j in range(1, m))
    edge = min(lo[0, 0]-hi[i, 0] for i in range(1, m))
    assert min(edge, gap) > 0
    # Sum ordered pairs of doubled masses, divide by 2*2*2.
    high = sum(a*hi[p] for p, a in w.items())
    print("width", m, "tests", (m-1)**2, "mixed gap", gap,
          "edge gap", edge, "upper numerator", high, "over", 8*m*Q)
    return Fraction(high, 8*m*Q)


def corner():
    return ([(1000*i, 0) for i in range(9)] +
            [(1000*i+500, 867) for i in range(5)] +
            [(1000*i, 1734) for i in range(5)] +
            [(0, 1734+1000*i) for i in range(1, 7)] +
            [(1500, 2601), (2500, 2601), (960, 3443),
             (960, 4443), (1960, 3495)])


def trial(L):
    pts = [(L-x if i else x, L-y if j else y) for x, y in corner()
           for i, j in product(range(2), repeat=2)]
    assert len(pts) == N and all(0 <= c <= L for p in pts for c in p)
    ds = [sq(p, q) for p, q in combinations(pts, 2)]
    assert len(ds) == 7140 and min(ds) >= 1000**2
    low = sum(roots(d)[0] for d in ds)
    print("side", L, "pairs", len(ds), "min squared", min(ds),
          "lower numerator", low, "over", L*Q)
    return Fraction(low, L*Q)


def main():
    u40, u39 = ref(40), ref(39)
    assert u40 < Fraction(5671958, 1000) < 5672
    assert u39 < Fraction(5688426, 1000)
    assert trial(40000) > Fraction(5675644, 1000) > 5675
    t = Fraction(1000, 39870)
    q = (t-Fraction(1, 40))/(Fraction(1, 39)-Fraction(1, 40))
    upper = (1-q)*u40+q*u39
    assert 0 < q < 1 and u40 < upper < Fraction(567406, 100)
    assert trial(39870) > Fraction(567417, 100)
    print("certified through", t)


if __name__ == "__main__":
    main()
