"""Exact independent checks for Paper III. Python 3.10+, standard library.

An entry [a,b] represents a+b sqrt(3). Length units here are 1/sqrt(8)
times the disk diameter, so squared contact length is 8.
No file, proof object or numerical solver from the earlier papers is used.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


@dataclass(frozen=True, slots=True)
class Z:
    a: int
    b: int = 0

    def __add__(self, x):
        if isinstance(x, int):
            return Z(self.a + x, self.b)
        return Z(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __neg__(self):
        return Z(-self.a, -self.b)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        if isinstance(x, int):
            return Z(self.a*x, self.b*x)
        return Z(self.a*x.a + 3*self.b*x.b, self.a*x.b + self.b*x.a)

    __rmul__ = __mul__

    def half(self):
        assert self.a % 2 == self.b % 2 == 0
        return Z(self.a//2, self.b//2)

    def pos(self):
        a, b = self.a, self.b
        if a < 0:
            return b > 0 and 3*b*b > a*a
        return (a > 0 or b > 0) if b >= 0 else a*a > 3*b*b

    def mod(self):
        # sqrt(3) -> 4 modulo 13.
        return (self.a + 4*self.b) % 13


def plus(p, q):
    return p[0]+q[0], p[1]+q[1]


def minus(p, q):
    return p[0]-q[0], p[1]-q[1]


def mult(a, p):
    return a*p[0], a*p[1]


def dot(p, q):
    return p[0]*q[0] + p[1]*q[1]


def turn(p):
    return -p[1], p[0]


def gap(p, q):
    d = minus(p, q)
    return dot(d, d)


def orbit(v):
    """Twelve equal steps, 30 degrees counterclockwise, no trigonometry."""
    out = []
    x, y = v
    for _ in range(12):
        out.append((x, y))
        x, y = (r*x-y).half(), (x+r*y).half()
    assert (x, y) == v
    return out


zero, r = Z(0), Z(0, 1)
O = zero, zero
H, D = 2+r, 1+r
W = 4*H
C = 2*H, 2*H
RIM = [9, 11, 12, 14, 16, 17, 19, 1, 2, 4, 6, 7]
WINGS = [10, 13, 15, 18, 0, 3, 5, 8]
SIDES = [(0, 18), (8, 10), (3, 5), (15, 13)]
NORMALS = [(1, 0), (-1, 0), (0, 1), (0, -1)]
rim = orbit((2*D, zero))
inner = orbit((D, r-1))


def cell():
    pts = {i: plus(C, v) for i, v in zip(RIM, rim)}
    pts.update({i: plus(C, v) for i, v in zip(
        WINGS, (v for j, v in enumerate(orbit((2*H, Z(2)))) if j % 3 != 1))})
    pts.update({20+j: plus(C, inner[(5-2*j) % 12]) for j in range(6)})
    pts[26] = C
    return [pts[i] for i in range(27)]


def contacts(p):
    edges = set()
    for i, j in combinations(range(len(p)), 2):
        g = gap(p[i], p[j]) - 8
        if g == zero:
            edges.add((i, j))
        else:
            assert g.pos(), (i, j, g)
    return edges


def rigidity(p, edges):
    for i, j in edges:
        a = [zero]*(2*len(p))
        a[2*i:2*i+2] = minus(p[i], p[j])
        a[2*j:2*j+2] = minus(p[j], p[i])
        yield [z.mod() for z in a]


def rank(rows):
    pivot = {}
    for v in rows:
        for i in range(len(v)):
            if v[i] % 13:
                if i not in pivot:
                    pivot[i] = [(a*pow(v[i], -1, 13)) % 13 for a in v]
                    break
                v = [(a-v[i]*b) % 13 for a, b in zip(v, pivot[i])]
    return len(pivot)


def unpack(z):
    assert len(z) == 2 and all(type(x) is int for x in z)
    return Z(*z)


def check_stress(p, rows):
    forces = [O]*len(p)
    assert len(rows) == len(set((i,j) for i,j,_ in rows))
    assert {(i,j) for i,j,_ in rows} == contacts(p)
    for i, j, w6 in rows:
        weight = unpack(w6)
        assert weight.pos()
        force = mult(weight, minus(p[j], p[i]))
        forces[i] = plus(forces[i], force)
        forces[j] = minus(forces[j], force)
    for pair, n in zip(SIDES, NORMALS):
        for i in pair:
            forces[i] = minus(forces[i], mult(12*H, n))
    assert all(f == O for f in forces)


def check_cell(certificate):
    pts = cell()
    for side, (i, j) in enumerate(SIDES):
        values = [p[side//2] if not side % 2 else W-p[side//2] for p in pts]
        assert {k for k,x in enumerate(values) if x == zero} == {i,j}
        assert all(x == zero or not (2-x).pos() for x in values)
        assert (pts[i][1-side//2], pts[j][1-side//2]) == (2*D, W-2*D)
    for x, y in product((zero, W), repeat=2):
        c = (x, y)
        d = [gap(c, p) for p in pts]
        assert d.count(4*D*D) == 4 and all(v == 4*D*D or (v-32).pos() for v in d)
        assert set(pts).intersection(plus(c, p) for p in rim) == {
            z for z in pts if gap(z, c) == 4*D*D}
    assert len(contacts(pts)) == 52 and len(contacts(pts[:20])) == 28
    check_stress(pts, certificate["full"])
    check_stress(pts[:20], certificate["open"])
    # Opposite sides share just the indicated wing pair. Use all closest
    # translations to check the identification and absence of extra contacts.
    for a,b in [(1,0), (0,1), (1,1), (1,-1)]:
        shift = (a*W, b*W)
        q = {plus(z, shift) for z in pts}
        shared = set(pts) & q
        assert len(shared) == (2 if not a*b else 0)
        assert all((gap(x,y)-8).pos() for x,y in product(set(pts)-q, q-set(pts)))
    print("Cells: 20/27 sites, 28/52 contacts. Both positive stresses balance.")
    # The profile in the certificate is twice the width-one profile.
    f = [tuple(map(unpack, p)) for p in certificate["mode"]]
    assert len(f) == 27 and f[20:] == [O]*7
    assert all(f[j+10] == mult(-1, f[j]) for j in range(10))
    for reflected in [False, True]:
        p = pts
        if reflected:
            p = [(x,W-y) for x,y in pts]
            f = [(x,-y) for x,y in f]
            ids = [p.index(t) for t in pts[:20]] + list(range(20,27))
            p, f = [p[i] for i in ids], [f[i] for i in ids]
            assert p[:20] == pts[:20]
        e = contacts(p)
        # Three rigid motions and a fourth witnessed by nonzero width give
        # rank <= 50. A nonzero minor modulo 13 proves equality over R.
        assert rank(rigidity(p, e)) == 50
        assert all(dot(minus(p[i],p[j]),minus(f[i],f[j])) == zero for i,j in e)
        assert sum(f[i][0] - f[j][0] for i,j in zip(SIDES[1], SIDES[0])) == Z(4)
        for s, (i,j) in enumerate(SIDES):
            assert f[j][1-s//2] - f[i][1-s//2] == (-2 if s<2 else 2)*H
        check_transfer(p, f, reflected)
    print("Both orientations: rank 50, side identities and four transfer rows.")


def ports(left, right):
    """Given velocities at bottom wings, evaluate the two corner links."""
    (u,v), (x,y) = left, right
    a, b = (u+v+x-y).half(), (u+v-x+y).half()
    assert a+b == u+v and a-b == x-y
    # Rotation speeds of left/right triangles are (u-a)/2, (x-a)/2
    # in doubled coordinates. Link projections have multipliers +1,-1.
    return (a-b)+(u-a), (a+b)+(x-a)


def check_transfer(p, f, reflected):
    a,b = ((2*H, 2*H-1) if reflected else (1-2*H, -2*H))
    rows = []
    for i,j,k in [(15,13,0),(0,18,3),(10,8,1),(5,3,2)]:
        # Rotate the outgoing side to the top of the supplying tile.
        def rotate(x):
            for _ in range(k):
                x = turn(x)
            return x
        assert rotate(minus(p[i], C)) == (Z(-2), 2*H)
        assert rotate(minus(p[j], C)) == (Z(2), 2*H)
        x,y = ports(rotate(f[i]), rotate(f[j]))
        assert (x,y) == ((2*a,2*b) if k%2 == 0 else (2*b,2*a))
        for sign, coeff in [(-1,x),(1,y)]:
            d = (Z(1), Z(sign))
            for _ in range((-k)%4):
                d = turn(d)
            rows.append((*d, -2*H, coeff))
    assert len(set(rows)) == 4
    assert rank([[z.mod() for z in row] for row in set(rows)]) == 4
    assert set(rows[i] for i in (2,5,6,7)) == set(rows)
    # Clamping the eight wings of an open tile fixes all its sites.
    m = list(rigidity(p[:20], contacts(p[:20])))
    m.extend([int(j == t) for j in range(40)] for i in WINGS for t in (2*i,2*i+1))
    assert rank(m) == 40


def check_slots():
    outer = [set() for _ in inner]
    for i,v in enumerate(inner):
        assert gap(v,O) == Z(8)
        for j,w in enumerate(rim):
            if gap(v,w) == Z(8):
                outer[i].add(j)
            else:
                assert (gap(v,w)-8).pos()
        assert outer[i] == {i,(i+1)%12}
        x,y = [minus(rim[j],v) for j in outer[i]]
        assert plus(x,y) == mult(r,v)
        assert dot(turn(x),y) != zero
    # The only links between different vertices of a single ring are
    # separated by two steps. Closer neighbours conflict.
    for i,j in combinations(range(12), 2):
        t = min(j-i, 12+i-j)
        g = gap(inner[i],inner[j])-8
        assert ((-g).pos() if t == 1 else g == zero if t == 2 else g.pos())
    # For any two distinct hole centres the minimum distance is H in
    # unit-diameter coordinates, including open tile to lattice vertex.
    assert (H-3).pos()
    counts = Counter({0:1})
    for size in range(3,7):
        for s in combinations(range(12), size):
            d = [j-i for i,j in zip(s, s[1:]+(s[0]+12,))]
            if min(d) >= 2 and max(d) < 6:
                counts[size+1] += 1
                if size == 6:
                    assert all(plus(inner[i-2],inner[(i+2)%12]) == inner[i] for i in s)
                    counts[6] += 1
    assert counts == {0:1,4:40,5:93,6:38,7:2}
    print("Independent hole alphabet:", dict(sorted(counts.items())))
    return counts


def check_numbers(p):
    # The sharp worst-case upper gap of the 0/4/7 prescription at
    # the high end is immaterial. We use the uniform sufficient margin 18.
    for h in range(6,90):
        for k in range(18,7*h-17):
            a = (2*k) % 7
            b = (k-4*a)//7
            assert 4*a+7*b == k and a >= 0 and b >= 0 and a+b <= h
    # mu is the positive solution of x^39 = 2 Z(1/x)^3.
    def entropy_test(a,b):
        return a**60 - 2*sum(c*b**j*a**(7-j) for j,c in p.items())**3*b**39

    assert entropy_test(135199237,10**8) < 0 < entropy_test(135199238,10**8)
    # At z=1/x, compare x^16/Z with the positive root R of
    # R^2-W R-W(Z-W)=0. The other root is negative.
    def row_test(a, b):
        from fractions import Fraction
        x = Fraction(a, b)
        z = 1/x
        total = sum(c*z**j for j, c in p.items())
        wheel = p[7]*z**7
        y = x**16/total
        return y*y-wheel*y-wheel*(total-wheel)

    assert row_test(135381830,10**8) < 0 < row_test(135381831,10**8)
    # x^3/(x-1)^2 is strictly increasing on (3,infinity).
    # Compare 27 x^3/(x-1)^2 exactly with 272+112 sqrt(7).
    def map_test(a,b):
        assert a > 3*b > 0
        scale = (a-b)**2*b
        t = 27*a**3 - 272*scale
        assert t > 0
        return t*t - 7*(112*scale)**2

    assert map_test(1887811086,10**8) < 0 < map_test(1887811087,10**8)
    # Suppressed-chain decoration count. Verify initial coefficients in
    # the expansion of 1/(1-18z+z^2) by the direct binomial sum.
    prev, curr = 0, 1
    for n in range(60):
        assert curr == sum(16**u * comb(n+u+1, n-u) for u in range(n+1))
        prev, curr = curr, 18*curr-prev
    # Samples from every residue class in the first six Pell grids.
    e,d = 0,1
    for _ in range(6):
        assert e*e+d*d == 4*e*d+1 and 0 <= e < d
        for k in range(d*d, d*d+d):
            width = e*k % d
            m = (k-e*width)//d
            assert d*m + e*width == k and m >= 0
            error = d*(Z(m+2*width)-r*width)-k
            assert (error == zero or error.pos()) and (Z(1)-error).pos()
        e,d = d,4*d-e
    print("Integer allocation and Pell samples, entropy and map-base bounds passed.")


def main():
    if not __debug__:
        sys.exit("Run without optimization: assertions are part of the checker.")
    cert = json.loads((HERE/"cell.json").read_text(encoding="utf-8"))
    check_cell(cert)
    check_numbers(check_slots())


if __name__ == "__main__":
    main()
