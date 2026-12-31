"""Rational checks for the slant joins, exponents and the low strips."""
from fractions import Fraction as Q


def exponents():
    r, d, a, z = map(Q, (".545", ".490", ".250", ".120"))
    w = (1 + r) / 2
    assert w > r and w - a > 1 - d and a > 2 * z and 4 > 7 * a
    costs = [w - 1, 2 * d - 1, 2 * r - 1 - z, w+r-1-Q(4,7),
             w+r-2, 2*w-2, 2*(w+r)-3]
    assert max(costs) == Q("-.020")
    print("costs", *costs)
    top = Q(".525")
    assert top - r == Q("-.020")
    assert (1+top-r)/2 + Q(".508") - 1 == Q("-.002")
    assert (1+top-r)/2 + Q(".890") - Q(4,7) - 1 < 0


def seams():
    # Doubled x.  Only relative positions matter.  Check the right join,
    # with its inner end at u-5-j/2 and its outer end at u+j/2.
    u = 107
    tested = 0
    for j in range(1, 40):
        for x in range(-200+j%2, u+j, 2):
            assert x != u+j
            inner = x >= u-10-j
            for dx, dj in [(2,0), (-2,0), (1,1), (-1,1), (1,-1), (-1,-1)]:
                y, k = x+dx, j+dj
                if y > u+k:
                    assert dj <= 0 and inner
                elif dj == 1 and inner:
                    assert y >= u-10-k
                tested += 1
    print(tested, "candidate steps; left by reflection")


if __name__ == "__main__":
    seams()
    exponents()
