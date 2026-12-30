"""Exact checks for ShallowTurns.md, including the horizontal rank loss."""
from fractions import Fraction as F


def constants():
    a, b = F(".866"), F(".867")
    assert a*a < F(3, 4) < b*b
    assert F(".773")**2 + (F(3, 2)-a)**2 < 1
    assert F(".973")**2 + (1-F(".773"))**2 < 1
    assert F(".71") > F(1, 2)*F(".969") + b/4
    assert F(".969")**2 > 1-F(1, 4)**2
    assert F(".99")**2 + (1-a)**2 < 1
    assert F(".634")**2 < F(1, 2)
    assert F(".634")**2 + F(".773")**2 < 1
    assert 2*F(".773") > 1+F(1, 2)
    assert 5*(2-2*a) < 2*a  # 5 tan(15 degrees) < sqrt(3)
    assert 5*(1-a) < 2*a
    assert 6*F(".99") > 5
    assert 1+b < 2*F(".99") and 2+b < 3*F(".99")
    # Uniform two-step estimate. Divide by u>0 and use u<=1/2.
    assert 3*F(1, 2) > F(".45")*(2*b+F(3, 2))
    assert F(".225")*F(3, 2) > F(".54")/2
    assert 1 < F(".54")*(1+a)
    # End heights in the corollary.
    y, h = F(".7"), F("1.2")
    assert 1-y*y/3 > (y + 2*(h-y)/5)**2
    assert F(3, 4)*(1-y*y) > (y/2 + (h-y)/4)**2


def rank(rows):
    a = [list(map(F, row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        for i in range(r+1, len(a)):
            if a[i][j]:
                c = a[i][j]/a[r][j]
                a[i] = [x-c*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def horizontal():
    # Coordinates scaled by 2 in x and 2/sqrt(3) in y.
    # The two velocity columns per point are rescaled inversely.
    q = [(0, 0), (2, 0), (4, 0), (1, 1), (3, 1)]
    rows = []
    for j, (x, y) in enumerate(q):
        if y == 0:
            rows.append([int(i == 2*j+1) for i in range(10)])
        for k, (s, t) in enumerate(q[:j]):
            if (x-s)**2 + 3*(y-t)**2 == 4:
                row = [0]*10
                row[2*j:2*j+2] = x-s, y-t
                row[2*k:2*k+2] = s-x, t-y
                rows.append(row)
    assert len(rows) == 10 and rank(rows) == 9


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    constants()
    horizontal()
    print("Six shallow sites: rational bounds and rank 9/10 verified.")
