"""Integer cut geometry. Cross-pair all surviving high lower/low upper positions."""
from itertools import product
from fractions import Fraction as F


def comparable(x, y, h, d):
    return abs(x-y) < 2*d and (min(x, y) > -h or max(x, y) < h)


def check(R, d):
    h, u = d-R, d+R
    cells = []
    accepted = 0
    for side in (-1,1):
        for c in range(R, R+2*d+1):
            for X,Y in product(range(c-d, c+d+1), repeat=2):
                if comparable(X, Y, h, d):
                    continue
                accepted += 1
                assert X != Y
                sign = 1 if X < Y else -1
                x,y = sorted((X,Y))
                if c == R:
                    assert x == -h and h <= y <= u
                else:
                    assert x == c-d and y == c+d
                if c < 2*d-R:
                    cells.append((side*c, sign, side*X, side*Y))
    pairs = sharp = two_tips = 0
    for (x, r, a, b), (y, s, c, e) in product(cells, repeat=2):
        if comparable(a,e,h,d) or comparable(c,b,h,d):
            continue
        if x*y > 0:
            assert x == y and r == s
            continue
        pairs += 1
        if abs(x) == R or abs(y) == R:
            assert abs(x) == abs(y) == R and r == -s
            two_tips += 1
        else:
            assert abs(x)+abs(y) >= 2*d and r == s
            sharp += abs(x)+abs(y) == 2*d
    return accepted, pairs, sharp, two_tips


def corners():
    # lower and upper tangent masses, complete central atom and joint part
    n = 0
    for m in range(1,36):
        for a,b in product(range(m+1), repeat=2):
            if a+b < m:
                continue
            horizontal = a+b-m    # scaled by alpha
            assert 2*horizontal+m-2*a+m-2*b == 0
            for k in range(min(a,b)+1):
                if a+b-k <= m:
                    n += 1
                    assert k >= horizontal
    return n


def bounds():
    E = F(1296, 1000)
    assert (1+F(2422,10000))**2 * E < 2
    assert ((1+F(1798,10000))*E-1)**2 < F(28,100)
    assert F(529,1000)**2 < F(28,100)
    assert F(162,100) * 2 * (1-F(3,5))**2 < F(866,1000)*F(3,5)
    assert F(866,1000)**2 < F(3,4)
    assert F(5,4)*2*F(1733,1000)*F(101,100)*21 < 92
    assert F(1733,1000)**2 > 3
    assert F(7,100)*1400 > 92
    for D in range(2,13):
        for R in range(2*D+1,3*D):
            for delta in range(R+D+1, 101):
                assert (2*delta-R-D)**2-(R+D)**2 == 4*delta*(delta-R-D)
                assert (R+2*delta-D)**2-(R+D)**2 == 4*(delta-D)*(R+delta)
                assert delta-R < R+delta-2*D < delta+R


if __name__ == "__main__":
    bounds()
    rows = [check(R,d) for d in range(2,19) for R in range(1,d)]
    totals = tuple(map(sum,zip(*rows)))
    assert min(totals) > 0
    print("admissible, opposite sides, sharp, two tangent", totals)
    print("couplings",corners())
