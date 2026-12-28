"""Rational inequalities in NineBands. Standard library only.

Run clocks.cpp and recursion.py separately to verify the two imported certificates.
"""
from fractions import Fraction as Q
from math import isqrt

scale = 10**22
lo = Q(isqrt(3 * scale**2), scale)
hi = lo + Q(1, scale)
assert lo**2 < 3 < hi**2
t0, t1 = 1 / (2 * hi), 1 / (2 * lo)
windows = {
    -40: ("1.29130", "1.29600"),
    -1: ("1.297", "1.312"),
    0: ("1.3128", "1.3200"),
    1: ("1.32001", "1.340"),
    2: ("1.37", "1.38"),
    3: ("1.48", "1.50"),
    4: ("1.99", "2.07"),
    5: ("2.14", "2.57"),
    6: ("3.99", "5.00"),
}


def width(j):
    dy = Q(2)**j
    return 1 / (2 * (t1 - dy * Q(".00291"))), 1 / (2 * (t0 - dy * Q(".00292")))


def outer_row(q, bound):
    # Find a rational h satisfying both strict inequalities.
    den = 10**10
    h = Q(isqrt(int((bound - 1) * den**2)) + 1, den)
    assert 1 + h*h > bound and q * (1 - h)**2 > bound


def upper_row(aspect, bound):
    den = 10**10
    h = Q(isqrt(int((bound - 1) * den**2)), den)
    assert Q(1, 2) <= h < 1 and 1 + h*h <= bound
    assert aspect < (1 + h*h) / (1 - h + h*h)


last = Q(0)
for j, (x, y) in windows.items():
    x, y = Q(x), Q(y)
    assert last < x < y
    last = y
    a, b = width(j)
    assert hi < a < b
    if j == -40:
        assert x < Q("1.2913021019141568998")
        assert b < Q(17320508078, 10000000001)
        assert Q(33173, 25600) < y
    elif j <= 0:
        w, d = { -1: (5, Q(".47")), 0: (112, Q(1, 8)) }[j]
        L = w + 2
        Z = 6*L + w
        assert Q(2*Z, Z + L) < a
        outer_row(min(5 + d*d*(1 + w), 6 + (1 - d)**2), x)
        upper_row(b, y)
    elif j <= 3:
        k = {1: 7, 2: 9, 3: 16}[j]
        assert Q(2*k, k+1) < a
        outer_row(k, x)
        upper_row(b, y)
    elif j == 5:
        assert Q(5, 2) < a and b < y
        d = Q(".618")
        assert min(1+3*d*d, 2+(1-d)**2) > x
    else:
        assert x < {4: 2, 6: 4}[j] < a and b < y
    print(f"{j:3d} width in ({float(a):.9f}, {float(b):.9f})  E in ({x}, {y})")
assert Q(".00291") * 2**7 > t1
print("nine disjoint intervals verified")


def inspect(rows, scale, bound):
    previous = None
    width = 0
    count = 0
    for row in rows:
        assert row[0] == scale and min(row) >= 0 and max(row) <= scale
        if previous is not None:
            assert len(row) == width + 1
            assert all(val >= max(previous[max(0, i-1):i+2]) for i, val in enumerate(row))
        energy = sum((a - b)**2 for a, b in zip(row, row[1:]))
        assert energy * bound.denominator > bound.numerator * scale**2
        width = len(row) - 1
        previous = row
        count += 1
    print("checked every entry", width, count)


inspect([[1000,0,0,0,0,0,0,0,618,0,618],
         [1000,1000,0,0,0,0,0,1000,618,618,618],
         [1000,1000,1000,0,0,0,1000,1000,1000,618,618],
         [1000,1000,1000,1000,0,1000,1000,1000,1000,1000,618]],
        1000, Q("2.14"))


def nested(w, d, x):
    A = 10**10
    h = Q(isqrt(int((x - 1) * A**2)) + 1, A)
    m = A * d.denominator
    H = int(m*h)
    D = int(m*(h+(1-h)*d))
    L = w+2
    Z = 6*L+w

    def rows():
        for j in range(Z):
            yield [m]*(j+1) + [0]*(2*Z-2*j-1) + [H]*(j+1)
        for j in range(L):
            tail = [m if abs((i+L) % (2*L) - L) <= j else H for i in range(4*L)]
            if j == 0:
                tail += [m] + [H]*(2*L-1) + [D if i % 2 == 0 else H for i in range(w+1)]
            else:
                tail += [m]*(j+1)+[H]*(2*L-2*j-1)+[m]*(2*j-1)+[D]*(L-j)
            yield [m]*Z + tail

    inspect(rows(), m, x)


nested(5, Q(".47"), Q("1.297"))
nested(112, Q(1, 8), Q("1.3128"))
