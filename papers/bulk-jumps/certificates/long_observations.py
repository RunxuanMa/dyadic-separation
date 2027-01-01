"""Test a single connected short anchor and optional omissions.
The last test checks an exact rational complete zigzag, including its
horizontal and two wall gaps. The eigenvalue estimates are analytic.
"""
from fractions import Fraction
from itertools import product
from short_observations import STEPS, vertices, rank


def test_rank(m, h, e):
    short = [j for j in range(h+1) if (j+e) % 2]
    long = [j for j in range(h+1) if not (j+e) % 2]
    assert rank(m, h, e, use_h=lambda i, j: not i % 2) == e
    for s, omitted in product([short[0], short[-1]], [long[0], long[-1]]):
        def choose(i, j):
            return (not i % 2 and j != omitted) or (j == s and abs(i-m) <= m//3)
        assert rank(m, h, e, use_h=choose) == 0
    return 4


def test_stars(m, h, e, omit):
    pts = vertices(m, h, e)
    for i, j in pts:
        wh = (1 if j in (0, h) else 2) if not i % 2 and j not in omit else 0
        sx = sy = 0
        for a, b in STEPS:
            if (i+a, j+b) not in pts:
                continue
            w = 1 if b else wh
            sx += a*w
            sy += b*w
        assert sx == ((i == 0)-(i == 2*m))*(2*wh+(1 if j in (0, h) else 2))
        assert sy == ((j == 0)-(j == h))*(1 if i in (0, 2*m) else 2)
    return len(pts)


def test_chain(m):
    # exactly m rational steps of length at least one, one nonflat
    t = Fraction(1, m)
    sigma = t*t
    left = sigma/7
    a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    stretch = sigma/m/3
    gaps, width, squares = Fraction(), Fraction(), Fraction()
    for i in range(m):
        r = 1+stretch if i % 3 else Fraction(1)
        x, y = (r*a, r*b) if i == m//2 else (r, 0)
        assert x*x+y*y == r*r
        width += x
        gaps += r-1
        squares += y*y/(r+x)
    right = m-sigma-left-width
    assert right >= 0
    assert gaps+left+right == squares-sigma
    assert 0 < gaps+left+right <= sigma


if __name__ == "__main__":
    cases = list(product(range(5, 18), [10, 13, 16], (0, 1)))
    print("strips without anchor, with anchor and omission:",
          len(cases), sum(test_rank(*x) for x in cases))
    print("tested stars:", sum(test_stars(m, h, e, omit)
          for m, h, e in cases for omit in [set(), {0, 1, h-1, h}, set(range(7))]))
    for m in range(2, 227):
        test_chain(m)
    print("rational chains:", m-1)
