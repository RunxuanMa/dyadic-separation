"""Check the nested-component certificate for 120 sites. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import isqrt
from pathlib import Path

from check_j120_lenses import A, B, C, R, constants

U = 10**11
D = 8*U
RATE = 10**5
H = F(29, 100)
K = F(17, 4)
N = 13


def trial(item):
    x = item["trial"]
    assert len(x) == 120
    assert all(len(row) == 2 and all(type(a) is int and 0 <= a <= U for a in row)
               for row in x)
    dd = [(a-c)**2+(b-d)**2 for (a, b), (c, d) in combinations(x, 2)]
    assert len(dd) == 7140 and min(dd)*item["l"]**2 >= (100*U)**2
    return F(sum(isqrt(s) for s in dd), U)


def orbit(item):
    w = Counter((a if i else U-a, b if j else U-b) for x, y in item["trial"]
                for a, b in ((x, y), (y, x)) for i, j in product((0, 1), repeat=2))
    assert sum(w.values()) == 960
    assert all(w[x, y] == w[y, x] == w[U-x, y] for x, y in w)
    return w


class Potential:
    def __init__(self, item):
        self.w = orbit(item)
        self.energy = F(sum(v*self.total(x, y) for (x, y), v in self.w.items()), 16*D)
        self.p = self.total(int(H*U), 0)

    def total(self, x, y):
        return sum(v*isqrt((a-x)**2+(b-y)**2) for (a, b), v in self.w.items())

    def excess(self, x, y):
        # Both threshold H and zero are exact multiples of 1/U.
        return self.total(int(x*U), int(y*U))-self.p + 2880

    def gradient(self):
        q = 10**8
        for k in range(290):
            y, z = k*(U//1000), (k+1)*(U//1000)
            total = 0
            for (a, b), v in self.w.items():
                if a:
                    d = max(y-b, b-z, 0)
                    t = isqrt(a*a+d*d)
                    total += v*((a*q+t-1)//t)
            assert total <= q*8*F(71, 4)*K

    def corner(self, m, n):
        h = H*m
        assert h+R < m/2
        z = [(-B+(B+h+R)*k/n)/m for k in range(n+1)]
        v = [(F(-1, 2)+(h+1)*k/n)/m for k in range(n+1)]
        w = [1]+[2]*(n-1)+[1]
        f = sum((1 if i == j else 2)*w[i]*w[j]*max(0, self.excess(z[i], z[j]))
                for i in range(n+1) for j in range(i+1))
        g = sum(w[i]*max(0, self.excess(0, a)) for i, a in enumerate(v))
        interior = ((B+h+R)/(2*n))**2*f/D
        boundary = (h+1)/(2*n)*g/D
        return (interior+2*C*boundary+K*(h+1)/6)/A


def counts(l, j, mode):
    if mode == 1:
        # One of two specified components, before the envelope hits the wall.
        u = max(0, j-2)
        return max(j, 2*j-2), u, u, max(0, j-12)
    if mode == 2:
        v = j+int(j >= 10)
        return max(j, 2*j-4), max(0, v-4), max(0, v-4), max(0, v-8)
    # One component or the average guarantee from a transverse separation.
    assert mode == 0
    d = l*l+(j-2)**2
    t = isqrt(d//1)
    t += int(t*t < d)
    c = max(j, min(2*j-4, 1+t))
    r = j-max(0, 4-(l-j)//2)
    assert 0 <= r <= j
    return c, min(14, r+max(0, r-1)//2), r, r


def schedules(l):
    table = [[counts(l, j, k) for k in range(3)] for j in range(1, N+1)]
    for a in range(N+1):
        for b in range(a+1):
            for c in range(b+1):
                previous = (0,)*4
                sched = []
                for j, (single, first, last) in enumerate(table, 1):
                    if j <= a:
                        v = first if j <= b else last
                        w = first if j <= c else last
                        val = tuple(x+y for x, y in zip(v, w))
                    else:
                        val = single
                    previous = tuple(map(max, previous, val))
                    sched.append(previous)
                yield sched


def verify_price(V, l, m, rows):
    assert len(rows) == 4
    assert all(len(w) == N and all(type(t) is int and t >= 0 for t in w) for w in rows)
    cut = [F(1, 2)-j/(2*l) for j in range(1, N+1)]
    levels = [F(a, 1000)/m for a in (0, 732, 866, 1732)]
    assert min(cut) >= 0 and max(levels) < F(1, 2)
    grid = sorted(set(cut+levels))

    def charge(x, y):
        return sum(w[j] for d, w in zip(levels, rows) if y >= d
                   for j in range(N) if x >= cut[j])

    for x in grid:
        for y in grid:
            assert (charge(x, y)+charge(y, x))*D <= RATE*max(0, -V.excess(x, y))
    costs = [sum(row[j]*q[k] for j, q in enumerate(s) for k, row in enumerate(rows))
             for s in schedules(l)]
    assert len(costs) == 560
    return F(min(costs), RATE)


def main(n=64):
    if not __debug__:
        raise RuntimeError("assertions required")
    assert type(n) is int and n > 0
    constants()
    assert 1732**2 < 3*10**6 and (F(71, 4)-14)**2 > 12
    assert all((j-3)**2 > (j-2)**2*F(3, 4) for j in range(10, N+1))
    data = json.loads(Path(__file__).with_name("j120_paths.json").read_text())
    trials = [trial(r) for r in data]
    assert data[3]["l"] == 1800
    V = Potential(data[3])
    V.gradient()
    end = 1775
    for r, s in zip(data, trials):
        a, b = r["l"], r["u"]
        assert type(a) is type(b) is int and a == end < b <= 1900
        end = b
        l, m = F(a, 100), F(b, 100)
        q = verify_price(V, l, m, r["price"])
        p = V.corner(m, n)
        upper = F(120*(V.p+960), D)-V.energy+4*p-2*q
        print(a, b, "corner x1000", -(-p*1000//1), "charge x100000", q*RATE,
              "upper x100", -(-upper*100//1), "trial x100", s*100//1)
        assert upper < s
    assert end == 1900
    print("strict separation through 4/71")


if __name__ == "__main__":
    main()
