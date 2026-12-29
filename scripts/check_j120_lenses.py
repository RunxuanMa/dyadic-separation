"""Exact checks for J120-lenses-zh.md. Python 3.9+, no numerical libraries.

The three price lists in each row are proposals, not trusted optimization
output. They are checked against every cell and every strip-count case.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, factorial

if not __debug__:
    raise RuntimeError("enable assertions")

U = 22*10**9
D = 2*U
A = F(8648, 10000)
C = F(1658, 10000)
K = F(36, 10)
R = F(17, 30)
B = F(4, 15)
RATE = 10000

# Each row uses [a/10,b/10] for side length, h/1000 for the cutoff.
TABLE = [
    (210, 211, 270, [
        [489, 818, 1292, 1853, 2396, 2959, 3566, 4295, 3104, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 1393, 5386, 6108, 6970, 5475, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2047, 8530, 9676, 1753, 0],
    ]),
    (211, 213, 260, [
        [485, 810, 1275, 1832, 2370, 2928, 3528, 4250, 4790, 667, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 4335, 6025, 6886, 7704, 159, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8021, 9539, 4303, 0],
    ]),
    (213, 216, 260, [
        [476, 795, 1241, 1792, 2319, 2866, 3452, 4162, 4687, 1148, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 3750, 5890, 6720, 7534, 884, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7111, 9272, 5244, 0],
    ]),
    (216, 220, 250, [
        [462, 773, 1189, 1734, 2245, 2777, 3343, 4034, 4537, 4184, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 564, 5695, 6480, 7300, 4310, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3409, 8895, 9012, 0],
    ]),
    (220, 227, 245, [
        [446, 745, 1123, 1660, 2152, 2664, 3203, 3871, 4348, 5072, 1201, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3764, 6155, 7009, 6707, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 687, 8443, 9599, 2087],
    ]),
    (227, 240, 240, [
        [419, 699, 1056, 1539, 2001, 2481, 2985, 3549, 4110, 4644, 4234, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 441, 5747, 6467, 7185, 2609, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4846, 8739, 6305],
    ]),
]


def constants():
    def atan(z, n):
        return sum((-1)**i*z**(2*i+1)/(2*i+1) for i in range(n))

    def sin(z, n):
        return sum((-1)**i*z**(2*i+1)/factorial(2*i+1) for i in range(n))

    u, v, w = F(1, 5), F(1, 239), F(8, 15)
    pl = 16*atan(u, 12)-4*atan(v, 13)
    ph = 16*atan(u, 13)-4*atan(v, 12)
    ll = 2*R*R*atan(w, 16)-B
    lh = 2*R*R*atan(w, 17)-B
    assert R*R-B*B == F(1, 4) and 3*R*R < 1
    assert F(4799, 10**5) < ll < lh < F(48, 1000)
    al, ah = pl*R*R-3*lh, ph*R*R-3*ll
    assert al > A and F(1657, 10000) < al/2-B < ah/2-B < C
    assert sin(ph*26/180, 7) < F(15, 34)
    assert sin(pl*6/180, 6) > F(1, 10)
    assert sin(pl*18/180, 6) > F(3, 10)
    assert 4*866**2 < 3*1000**2


def trial_points(a):
    # Separation unit 10^6, side a/10.
    t, s = 10**6, 866026
    side = a*10**5
    z = ([(0, i*t) for i in range(10)] +
         [(s, i*t+t//2) for i in range(5)] +
         [(2*s, i*t) for i in range(4)] +
         [(2*s+i*t, 0) for i in range(1, 8)] +
         [(2*s+t, t), (2*s+2*t, t), (2*s+t, 2*t), (2*s+7*t//2, s)])
    pts = [(side-x if i else x, side-y if j else y) for x, y in z
           for i, j in product((0, 1), repeat=2)]
    assert len(pts) == 120 and all(0 <= x <= side for p in pts for x in p)
    return pts, side


def trial(a):
    z, s = trial_points(a)
    ds = [(x-i)**2+(y-j)**2 for (x, y), (i, j) in combinations(z, 2)]
    assert len(ds) == 7140 and min(ds) >= 10**12
    return F(sum(isqrt(d*10**12) for d in ds), s*10**6)


def weights():
    z, s = trial_points(220)
    assert U % s == 0
    count = Counter((x*(U//s), y*(U//s)) for a, b in z
                    for x, y in [(a, b), (b, a)])
    assert sum(count.values()) == 240
    for (x, y), n in count.items():
        assert count[y, x] == count[U-x, y] == n
    return count


W = weights()


def floor_sum(x, y):
    # Input coordinates are in units 1/U. Return a sum in units 1/D.
    return sum(n*isqrt((x-i)**2+(y-j)**2) for (i, j), n in W.items())


def low(x, y=0):
    return floor_sum(int(x*U), int(y*U))-480


def high(x, y=0):
    return floor_sum(int(x*U), int(y*U))+720


def gradient():
    # Bound the absolute negative part of either gradient component.
    # Along the other coordinate, use cells of length .001.
    for k in range(270):
        lo, hi = k*(U//1000), (k+1)*(U//1000)
        bound = 0
        for (x, y), n in W.items():
            if x:
                d = max(lo-y, y-hi, 0)
                bound += F(n*x, isqrt(x*x+d*d))
        assert bound <= K*2*21


def corner_estimate(m, h, N=64):
    H = m*h
    assert H+R < m/2
    p = low(h)
    z = [(-B+(B+H+R)*k/N)/m for k in range(N+1)]
    v = [(F(-1, 2)+(H+1)*k/N)/m for k in range(N+1)]
    t = [1]+[2]*(N-1)+[1]
    # On each cell a convex function is below bilinear interpolation.
    volume = sum((2 if i != j else 1)*t[i]*t[j]*max(0, high(z[i], z[j])-p)
                 for i in range(N+1) for j in range(i+1))
    integral = ((B+H+R)/(2*N))**2*volume/D
    boundary = (H+1)/(2*N)*sum(t[j]*max(0, high(0, v[j])-p)
                                for j in range(N+1))/D
    return (integral+2*C*boundary+K*(H+1)/6)/A


def verify_prices(l, m, h, weights):
    assert len(weights) == 3
    assert all(len(row) == 17 and all(type(x) is int and x >= 0 for x in row)
               for row in weights)
    # All thresholds refer to the unit square.
    t = [F(1, 2)-j/(2*l) for j in range(1, 18)]
    d = [F(0), F(866, 1000)/m, F(1732, 1000)/m]
    grid = sorted(set(t+d))
    assert grid[0] == 0 and grid[-1] < F(1, 2)

    def charge(x, y):
        return sum(row[j] for level, row in zip(d, weights) if y >= level
                   for j in range(17) if x >= t[j])

    p = low(h)
    for x in grid:
        for y in grid:
            assert (charge(x, y)+charge(y, x))*D <= RATE*max(0, p-high(x, y))
    # A single orientation. The first exceptional width can be different
    # after rotation. The value 18 means no exception.
    val = []
    for first in range(1, 19):
        total = 0
        for j in range(1, 18):
            good = j < first
            ceil_dist = isqrt((l*l+(j-2)**2).numerator //
                              (l*l+(j-2)**2).denominator)
            if ceil_dist**2 < l*l+(j-2)**2:
                ceil_dist += 1
            c = max(j, min(2*j-(2 if good else 4), 1+ceil_dist))
            if good:
                a, b = max(0, j-(2 if j >= 6 else 4)), max(0, j-12)
            else:
                a, b = max(0, j-(3 if j >= 10 else 4)), max(0, j-(7 if j >= 10 else 8))
            total += sum(n*row[j-1] for n, row in zip((c, a, b), weights))
        val.append(total)
    return F(min(val), RATE)


def main():
    constants()
    gradient()
    energy_low = F(sum(n*floor_sum(x, y) for (x, y), n in W.items()), 4*D)
    last = 210
    for a, b, r, prices in TABLE:
        assert a == last < b <= 240 and 0 < r <= 270
        last = b
        l, m, h = F(a, 10), F(b, 10), F(r, 1000)
        cost = verify_prices(l, m, h, prices)
        corner = corner_estimate(m, h)
        upper = F(120*high(h), D)-energy_low+4*corner-2*cost
        lower = trial(a)
        print(a, b, "corner up x1000", -(-1000*corner//1), "price", cost,
              "upper up x100", -(-100*upper//1), "lower down x100", 100*lower//1)
        assert upper < lower
    assert last == 240
    print("strict separation through 1/21")


if __name__ == "__main__":
    main()
