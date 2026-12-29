"""Integer replay of the two-point disk cover for 120 sites. No solver required."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import isqrt
from pathlib import Path

from check_j120_paths import U, D, N, Potential, trial, counts

Q = 10**7
DEPTHS = (0, 732, 866, 1732)


def lower(l, price):
    totals = []
    tables = []
    for j in range(1, N+1):
        # Cap the single-component support bound only, before prefix maxima.
        z, p, r, d = counts(l, j, 0)
        tables.append(((z, min(13, p), r, d), counts(l, j, 1), counts(l, j, 2)))
    for a in range(N+1):
        for b in range(a+1):
            for c in range(b+1):
                row = (0,)*4
                cost = 0
                for j, (single, first, last) in enumerate(tables, 1):
                    left = first if j <= b else last
                    right = first if j <= c else last
                    values = (tuple(x+y for x, y in zip(left, right))
                              if j <= a else single)
                    row = tuple(map(max, row, values))
                    cost += sum(w*x for w, x in zip(price[j-1], row))
                totals.append(cost)
    assert len(totals) == 560
    return min(totals)


def cover(data, V, *, size=N, depths_milli=DEPTHS):
    a, b, p = data["l"], data["u"], data["p"]
    assert type(p) is int
    price = data["price"]
    assert len(price) == size
    assert all(len(row) == len(depths_milli) and all(type(w) is int and w >= 0 for w in row)
               for row in price)

    # Physical coordinates are on the scale of the largest box b/100.
    h = 12*1000*(2*a)*2**20
    extent = h*b//100
    cut = [extent*(a-100*j)//(2*a) for j in range(1, size+1)]
    depths = [h*k//1000 for k in depths_milli]
    knots = sorted(set(cut+depths+[extent//2]))
    assert knots[0] == 0 and knots[-1] == extent//2
    radius = 577*h//1000
    width = 154*h//1000
    centers = []
    for i, j, w in data["disks"]:
        assert all(type(v) is int and v >= 0 for v in (i, j, w))
        centers.extend([(h*i//12, h*j//12, w), (h*j//12, h*i//12, w)])

    @lru_cache(None)
    def upper(x, y):
        # D times an upper bound on the continuous potential.
        if x > y:
            return upper(y, x)
        return V.total(x*U//extent, y*U//extent)+960

    def charge(x, y):
        return sum(w for c, row in zip(cut, price) if x >= c
                   for d, w in zip(depths, row) if y >= d)

    nodes = 0
    levels = 0

    def check(x, u, y, v, avail, c, level):
        nonlocal nodes, levels
        nodes += 1
        levels = max(levels, level)
        if upper(x, y)*Q <= c*D:
            return
        avail = [(i, j, w) for i, j, w in avail
                 if max(i-u, x-i, 0)**2+max(j-v, y-j, 0)**2 <= radius**2]
        inside = [(i, j, w) for i, j, w in avail
                  if (2*i-x-u)**2+(2*j-y-v)**2 <= 4*radius**2]
        for r, s in product((x, u), (y, v)):
            # A fixed subset on this whole rectangle. Do not clip at zero.
            total = sum(w*min(width, radius-isqrt((r-i)**2+(s-j)**2)-1)
                        for i, j, w in inside)
            if upper(r, s)*Q*width > (c*width+total)*D:
                break
        else:
            return
        assert level < 20 and (x+u) % 2 == (y+v) % 2 == 0, (x, u, y, v)
        m, n = (x+u)//2, (y+v)//2
        for i, j in ((x, m), (m, u)):
            for r, s in ((y, n), (n, v)):
                check(i, j, r, s, avail, c, level+1)

    for k, (x, u) in enumerate(zip(knots, knots[1:])):
        for y, v in zip(knots[k:], knots[k+1:]):
            check(x, u, y, v, centers, p-charge(x, y)-charge(y, x), 0)
    return nodes, levels, sum(w for i, j, w in centers)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    assert 3*577**2 < 1000**2 and 1732**2 < 3*10**6
    assert N == 13 and (17-13)**2 > 12
    assert all((j-3)**2 > (j-2)**2*F(3, 4) for j in range(10, N+1))
    rows = json.loads(Path(__file__).with_name("j120_kernels.json").read_text())
    start = 1700
    for data in rows:
        a, b = data["l"], data["u"]
        assert type(a) is type(b) is int and a == start < b <= 1775
        start = b
        s = trial(data)
        V = Potential(data)
        nodes, levels, weights = cover(data, V)
        price = lower(F(a, 100), data["price"])
        bound = F(120*data["p"] + 4*weights - 2*price, Q)-V.energy
        print(a, b, "boxes", nodes, "depth", levels, "weight", weights,
              "charge", price, "upper x100", -(-bound*100//1), "trial x100", s*100//1)
        assert bound < s
    assert start == 1775
    print("strict comparison through 1/17")


if __name__ == "__main__":
    main()
