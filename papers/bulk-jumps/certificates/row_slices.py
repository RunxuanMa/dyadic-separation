"""Rational and finite array checks for RowSlices, not a contact search."""
from fractions import Fraction as F
from itertools import product
from random import Random

e = F(12913, 10000)
S = F(574, 1000)


def certify(eta, delta, initial, pairs):
    eta, delta, u = (F(i, 10000) for i in (eta, delta, initial))
    assert (1+delta-F(1, 2))**2 < e*(S/2-eta)
    assert u < F(1, 2)
    assert u**2 + (1+delta-u)**2 < e*(S-2*eta)
    for h, target in pairs:
        h, target = F(h, 10000), F(target, 10000)
        assert F(1, 2) <= h < 1
        assert (S-2*eta-u*u/e)*(1+h*h) >= 1-h+h*h
        assert 1+delta-target > 0 and (1+delta-target)**2*(1+h*h) < e
        u = target
    return u


def rational():
    assert (S+2*F(16, 10000))**2 < F(1, 3)
    a = certify(10, 1000, 2916,
                [(8542, 2360), (7059, 1717), (6295, 1384),
                 (6049, 1277), (5985, 1250)])
    b = certify(10, 200, 1796, [(6365, 614), (5719, 336), (5666, 320)])
    c = certify(0, 0, 1528, [(6086, 293), (5609, 90)])
    assert [2*a, 2*b, 2*c] == [F(1, 4), F(64, 1000), F(18, 1000)]
    cap = F(1296, 1515)
    assert 1-2*b-cap > F(80, 1000)
    assert ((1-2*b)/cap-1)*F(3, 50) > F(56, 10000)
    print("narrow power caps", 2*a, 2*b, 2*c)


def connecting_columns():
    cases = 0
    for m in range(1, 13):
        for x, y, a, b in product(range(m+1), repeat=4):
            if abs(x-y) > a+1+b:
                continue
            # Closest possible mouths after a and b long-row intervals.
            u = max(x-a, min(y, x+a))
            v = max(y-b, min(u, y+b))
            assert 0 <= u <= m and 0 <= v <= m
            assert abs(x-u) <= a and abs(y-v) <= b and abs(v-u) <= 1
            cases += 1
    print("integer mouth choices", cases)


def cones():
    rng = Random(1)
    count = 0
    for m in range(1, 24):
        for _ in range(40):
            def advance(row):
                return [max(row[max(0, i-1):i+2]) for i in range(m+1)]
            # True ordered array, then independent bounded perturbations.
            a = [0]*(m+1)
            data = []
            for j in range(m):
                a = [q+rng.randrange(20) for q in advance(a)]
                data.append([q+rng.randrange(-2, 3) for q in a])
            data = [row for row in data if rng.randrange(3)]
            if not data:
                continue
            previous = [-10]*(m+1)
            for j, row in enumerate(data):
                v = [max(q, s) for q, s in zip(advance(previous), row)]
                w = [max(data[k][i] for k in range(j+1)
                         for i in range(max(0, x-j+k), min(m, x+j-k)+1))
                     for x in range(m+1)]
                assert v == w and all(0 <= q-p <= 4 for q, p in zip(v, row))
                d = [x-y for x, y in zip(row, row[1:])]
                lhs = sum((x-y)**2 for x, y in zip(v, v[1:]))
                assert lhs >= sum(x*x for x in d)-16*sum(map(abs, d))
                previous = v
                count += 1
    print("rows after deletion", count)


if __name__ == "__main__":
    rational()
    connecting_columns()
    cones()
