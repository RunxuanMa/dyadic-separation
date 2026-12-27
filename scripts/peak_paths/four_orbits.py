"""Rational affine checks for FourOrbits.md. Run with assertions enabled.

The shifts use the complementary horizontal step for D=23.
The dyadic counts are regression checks for the exact all-level proof.
"""
from fractions import Fraction as F
from itertools import product
from two_atoms import step, population, SEEDS


def change(d, y, q):
    if d == 23:
        if y == "0":
            return [(q, F(1, 2)-q)]
        if y == "1":
            return [(q/2, q), (-q, -q/2)]
    elif d == 47:
        a = F(1, 2)-q
        if y == "1":
            return [(q/2, a), (-a, -q/2)]
        if y == "2":
            return [(a, q)]
    assert y == "3"
    return [(-q/2, q/2)]


def inside_interval(corners, shift, parts):
    # On one whole cell choose one interval and one translate by Z/2.
    for j in range(len(parts(corners[0][0]))):
        for r in range(-30, 31):
            def test(q, x):
                a, b = parts(q)[j]
                return a <= x+shift*q-F(r, 2) <= b
            if all(test(q, x) for q, x in corners):
                return True
    return False


def test(d):
    forward = d == 23
    def cuts(q):
        if forward:
            return (q/2, (22-94*q)/4, (6-24*q)/4, F(1, 4)-q/2)
        return ((1-3*q)/2, (-12+42*q)/4, (-2+8*q)/4, F(1, 4)-q/2)

    def allowed(q):
        a, b = sorted([q/2, F(1, 4)-q/2])
        return [(a, b), (-b, -a)]

    if forward:
        lo, hi = F(22904126, 10**8), F(22904128, 10**8)
        assert 0 < 7-d*hi < 7-d*lo and (7-d*hi)**2 < 3 < (7-d*lo)**2
        table = [(23, "1313031313113131303131", 460),
                 (24, "13130313131131313031313", 503),
                 (24, "13131303131131313031313", 505)]
    else:
        lo, hi = F(29217128, 10**8), F(29217131, 10**8)
        assert 0 < d*lo-12 < d*hi-12 and (d*lo-12)**2 < 3 < (d*hi-12)**2
        table = [(-10, "3231331323", 132), (-11, "13231331323", 157),
                 (-11, "13231332313", 155)]
    for q in (lo, hi):
        a, b, c, e = cuts(q)
        assert 0 < a < b < c < e < F(1, 4)
        K = 1/abs(4*q-1)
        assert F(2*d*29, 64*40*100)*K > F(1, 20)
        if forward:
            assert 2*d*q > 4*F(173205081, 10**8) > d*q
        else:
            assert 2*d*(1-3*q) > 4*F(173205081, 10**8) > d*(1-3*q)
    for i, (shift, word, total) in enumerate(table):
        corners = [(q, cuts(q)[i+j]) for q, j in product([lo, hi], range(2))]
        for t in [shift, 0 if forward else 1]:
            assert inside_interval(corners, t, allowed)
        indices = list(range(1, shift) if forward else range(shift+1, 1))
        assert len(word) == len(indices)
        assert total == sum(abs(shift-j)*int(a) for j, a in zip(indices, word))
        for j, a in zip(indices, word):
            assert inside_interval(corners, j, lambda q: change(d, a, q))
        for q in (lo, hi):
            c = total-4*shift*(shift-1)*q
            assert (c if forward else -c) < -F(72, 100)
        assert abs(2*shift-1)+1 < 2*F(72, 100)*40
        print("D", d, "shift", shift, "sum", total)


def distribution():
    lo, hi = F(173205080, 10**8), F(173205081, 10**8)
    a = [-2+3*lo, 1+2*lo, -1+4*lo, 3+4*lo]
    b = [-2+3*hi, 1+2*hi, -1+4*hi, 3+4*hi]
    for i in range(3):
        assert 0 < b[i] < a[i+1]
    assert b[3] < (2+lo)*a[0]
    assert max((b[1]/a[0])**2, (b[2]/a[1])**2, ((2+hi)*b[0]/a[3])**2) < 2
    assert 28047 < 10000*(a[3]/b[2])**2 < 10000*(b[3]/a[2])**2 < 28048
    x, y = -1, 4
    terms = []
    for _ in range(12):
        terms.append(population(x, y))
        x, y = step(x, y)
    assert terms[:4] == [0, 44, 525, 6975]
    assert [(terms[i+4]-terms[i]) % 32 for i in range(4)] == [0, 24, 8, 0]
    assert all((terms[i+8]-2*terms[i+4]+terms[i]) % 64 == 32 for i in range(4))
    for d in range(7, 18):
        mod = 2**d
        hit = set()
        for x, y in SEEDS+((-1, 4),):
            for _ in range(mod):
                hit.add(population(x, y) % mod)
                x, y = step(x, y)
                x %= 2*mod
                y %= 2*mod
        assert hit == {i for i in range(mod)
                       if i % 8 != 1 or i % 32 == 1 or i % 128 == 113}
        assert 128*len(hit) == 117*mod
    print("gap and dyadic image checks passed")


if __name__ == "__main__":
    test(23)
    test(47)
    distribution()
