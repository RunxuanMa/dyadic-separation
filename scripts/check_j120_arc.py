"""Exact certificates for the 120-point arc. Python 3.9+, standard library.

An inverse proposal uses floats. All accept/reject tests use integers.
"""
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

T = 10**32
D = 156
N = 39
H = 113
Q = 110
R = 119
ALL = tuple(range(120))
REST = tuple(i for i in ALL if i not in (Q, R))
LOOSE = (8, 12, 22, 32, 44, 86, 102)
CORE = tuple(i for i in REST if i not in LOOSE)
UL = 19167457
UH = 19167458
UD = 10**12


class I:
    def __init__(self, l, r):
        assert type(l) is int and type(r) is int and l <= r
        self.l = l
        self.r = r

    def __repr__(self):
        return "[%d,%d]" % (self.l, self.r)

    def __neg__(self):
        return I(-self.r, -self.l)

    def __add__(self, x):
        if type(x) is int:
            return I(self.l+x*T, self.r+x*T)
        return I(self.l+x.l, self.r+x.r)

    __radd__ = __add__

    def __sub__(self, x):
        return self+(-x)

    def __rsub__(self, x):
        return (-self)+x

    def __mul__(self, x):
        if type(x) is int:
            if x >= 0:
                return I(self.l*x, self.r*x)
            return I(self.r*x, self.l*x)
        a = (self.l*x.l, self.l*x.r, self.r*x.l, self.r*x.r)
        return I(min(a)//T, -(-max(a)//T))

    __rmul__ = __mul__

    def __truediv__(self, x):
        if type(x) is int:
            assert x != 0
            if x < 0:
                return (-self)/(-x)
            return I(self.l//x, -(-self.r//x))
        assert x.l*x.r > 0
        return self*I((T*T)//x.r, -((-T*T)//x.l))

    def size(self):
        return max(self.r, -self.l)

    def root(self):
        assert self.l >= 0
        return I(isqrt(T*self.l), isqrt(T*self.r)+1)

    def mid_float(self):
        return (self.l+self.r)/(2*T)

    def inside(self, lo, hi, scale):
        assert lo*T < scale*self.l <= scale*self.r < hi*T, self


def fixed(n, d=1):
    return I(n*T, n*T)/d


def sym(n, d):
    assert T % d == 0
    return I(-n*(T//d), n*(T//d))


Z = fixed(0)
ONE = fixed(1)
SQ = fixed(3).root()
UU = I(0, T//50000)
TIP = I(UL*(T//UD), UH*(T//UD))


def dot(a, b):
    return sum((x*y for x, y in zip(a, b)), Z)


def diff(a, b):
    return [x-y for x, y in zip(a, b)]


def inverse(a):
    n = len(a)
    rows = [x[:]+[float(i == k) for k in range(n)] for i, x in enumerate(a)]
    for i in range(n):
        j = max(range(i, n), key=lambda j: abs(rows[j][i]))
        rows[i], rows[j] = rows[j], rows[i]
        d = rows[i][i]
        v = rows[i] = [x/d for x in rows[i]]
        for j, row in enumerate(rows):
            if i != j and row[i]:
                c = row[i]
                rows[j] = [x-y*c for x, y in zip(row, v)]
    return [row[n:] for row in rows]


def forms(data):
    # Coefficients (a+b sqrt(3))/D of the 39 unknowns and d.
    rows = []
    for row in data["forms"]:
        out = [(0, 0)]*(N+1)
        for j, a, b, c in row:
            assert 0 <= j <= N and c > 0 and D % c == 0
            out[j] = (a*(D//c), b*(D//c))
        rows.append(out)
    assert len(rows) == 2*len(REST)+1
    return rows


def sub(a, b):
    return [(x-u, y-v) for (x, y), (u, v) in zip(a, b)]


def pair(rows, i, j):
    a, b = 2*REST.index(i), 2*REST.index(j)
    return [sub(rows[a+k], rows[b+k]) for k in range(2)]


def gram(a):
    # Full coefficient matrix of the squared length, in units D^-2.
    terms = {}
    for row in a:
        items = [(i, u, v) for i, (u, v) in enumerate(row) if u or v]
        for i, u, v in items:
            for j, w, x in items:
                if i <= j:
                    p, q = terms.get((i, j), (0, 0))
                    terms[i, j] = p+u*w+3*v*x, q+u*x+v*w
    return tuple(sorted((k, v) for k, v in terms.items() if v != (0, 0)))


def convert(row):
    return [(fixed(a)+b*SQ)/D for a, b in row]


def frame(data, rows):
    edges = data["edges"]
    assert len(edges) == N and all(i in REST and j in REST and i != j for i, j in edges)
    unit = {gram(pair(rows, i, j)) for i, j in edges}
    assert len(unit) == N
    active = set()
    for i, j in combinations(REST, 2):
        if gram(pair(rows, i, j)) in unit:
            active.add((i, j))
    assert len(active) == 232
    wall = set()
    for i in REST:
        for k in range(2):
            a = rows[2*REST.index(i)+k]
            if all(t == (0, 0) for t in a):
                wall.add((i, k))
            elif a == rows[-1]:
                wall.add((i, k+2))
    assert len(wall) == 33 and (107, 2) in wall and (H, 3) in wall
    assert sub(rows[-1], rows[2*REST.index(H)]) == [(0, 0)]*N+[(D, 0)]
    return active, wall, [[convert(a) for a in pair(rows, i, j)] for i, j in edges]


def system(edges, x, d):
    v, jac = [], []
    for e in edges:
        a, b = [dot(row, x+[d]) for row in e]
        v.append((a*a+b*b-1)/2)
        jac.append([a*r+b*s for r, s in zip(*e)])
    return v, jac


def mv(a, x):
    return [dot(row, x) for row in a]


def certify_branch(data, edges):
    c = [fixed(x, 10**23) for x in data["center"]]
    h = [fixed(x, 10**11) for x in data["slope"]]
    assert len(c) == len(h) == N
    f0, j0 = system(edges, c, ONE)
    mat = inverse([[x.mid_float() for x in row[:N]] for row in j0])
    z = [[fixed(round(x*10**13), 10**13) for x in row] for row in mat]
    d = I(T-201*(T//10**12), T)
    f, _ = system(edges, c, d)
    _, jac = system(edges, [x+sym(1, 10**7) for x in c], d)
    cols = list(zip(*jac))
    error = max(sum((dot(r, col)-int(i == j)).size()
                    for j, col in enumerate(cols[:N])) for i, r in enumerate(z))
    res0 = max(x.size() for x in mv(z, f0))
    res = max(x.size() for x in mv(z, f))
    assert error*1000 < T and res*10**8 < T and res0*10**20 < T
    # Derivative with respect to s=1-d. Re-evaluate on a smaller ball.
    _, jac = system(edges, [x+sym(2, 10**8) for x in c], d)
    err = max(a.size() for a in mv(z, mv(jac, h+[-1])))
    print("residuals times", T, error, res0, res, err)
    assert err*10**5 < 999*T//1000
    return [x+sym(2, 10**20) for x in c], [x+sym(1, 10**5) for x in h]


def linear(rows, x0, slope):
    c = [convert(row) for row in rows]
    return mv(c, x0+[1]), mv(c, slope+[-1])


def lift(affine, u):
    x0, dx = affine
    d = (ONE-u*u).root()
    assert d.l >= T-201*(T//10**12) and d.r <= T+1
    d = I(d.l, min(T, d.r))
    du = u/d
    x = [t+(1-d)*h for t, h in zip(x0, dx)]
    v = [du*h for h in dx]
    L = x[-1]
    a = [None]*120
    b = [None]*120
    for j, i in enumerate(REST):
        a[i] = x[2*j:2*j+2]
        b[i] = v[2*j:2*j+2]
    a[R], b[R] = [L, L-u], [v[-1], v[-1]-1]
    h = (L-u-a[107][1])/2
    dh = (v[-1]-1-b[107][1])/2
    r = (ONE-h*h).root()
    a[Q] = [L-r, L-u-h]
    b[Q] = [v[-1]+h*dh/r, v[-1]-1-dh]
    return a, b, d, L, v[-1]


def scores(coords, active, wall, check):
    p, velocity, d, L, dl = coords
    s = ds = Z
    g = [[Z, Z] for _ in ALL]
    if check:
        # The R walls (right, top) are L-x_R=0 and L-y_R=u.
        for i in ALL:
            for k in range(4):
                if (i, k) in wall or (i == R and k in (2, 3)):
                    continue
                gap = p[i][k] if k < 2 else L-p[i][k-2]
                assert gap.l > 0
    special = {(H, R), (107, Q), (Q, R), (87, Q)}
    n = 0
    for i, j in combinations(ALL, 2):
        v = diff(p[i], p[j])
        l = dot(v, v).root()
        n += 1
        if check and (i, j) not in active and (i, j) not in special:
            assert l.l > T, (i, j, l)
        s += l
        ds += dot(v, diff(velocity[i], velocity[j]))/l
        for k in range(2):
            c = v[k]/l
            g[i][k] += c
            g[j][k] -= c
    assert n == 7140
    return s/L, (ds-(s/L)*dl)/L, g


def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def two(a, b, f):
    c = cross(a, b)
    return cross(f, b)/c, cross(a, f)/c


def forces(data, active, p, g):
    mass = {}
    f = [row[:] for row in g]
    assert len(data["free"]) == len(LOOSE)+1
    for i, row in zip(LOOSE+(Q,), data["free"]):
        jj = [j for j, _ in row]
        assert len(jj) >= 2 and len(set(jj)) == len(jj)
        if i == Q:
            assert jj == [107, R]
        else:
            assert all(j in CORE and (min(i, j), max(i, j)) in active for j in jj)
        v = [diff(p[i], p[j]) for j in jj]
        w = [fixed(t, 10**9) for _, t in row]
        # Keep all but the first two weights fixed. Solve exactly for the first two.
        target = [-g[i][k]-dot(w[2:], [u[k] for u in v[2:]]) for k in (0, 1)]
        det = cross(v[0], v[1])
        assert det.l*10 > 7*T or det.r*10 < -7*T
        w[:2] = two(v[0], v[1], target)
        assert len(w) <= 4
        mass[i] = sum(t.r for t in w)
        assert mass[i] < 240*T
        if i == 8:
            assert mass[i] < 32*T and min(t.l for t in w)*100 > 17*T
            assert det.l*100 > 85*T or det.r*100 < -85*T
        elif i == Q:
            assert min(t.l for t in w) > 30*T
        else:
            assert min(t.l for t in w) > 5*T
        for j, a, u in zip(jj, w, v):
            assert a.l > 0
            for k in (0, 1):
                f[j][k] -= a*u[k]
    assert f[R][0].l > 0 and f[R][1].l > 170*T
    return f, mass


def matrix(p, active, wall):
    rows = []
    for i, j in sorted(active):
        if i in CORE and j in CORE:
            v = diff(p[i], p[j])
            rows.append({2*CORE.index(a)+k: b*v[k] for a, b in ((i, 1), (j, -1))
                         for k in range(2)})
    for i, k in sorted(wall):
        if i in CORE:
            rows.append({2*CORE.index(i)+k % 2: ONE if k < 2 else -ONE})
    assert len(rows) == 248 and len(CORE) == 111
    return rows


def propose_right(rows, n):
    a = [{j: x.mid_float() for j, x in row.items()} for row in rows]
    normal = [[0.]*n for _ in range(n)]
    for row in a:
        for i, x in row.items():
            for j, y in row.items():
                normal[i][j] += x*y
    g = inverse(normal)
    return [[round(sum(x*g[i][j] for i, x in row.items())*10**10) for j in range(n)]
            for row in a]


def certify_right(rows, active, w0):
    n = 2*len(CORE)
    B = propose_right(rows, n)
    assert len(B) == len(rows)
    assert all(len(row) == n and all(type(v) is int for v in row) for row in B)
    # Check ||A^t B - I||_infty, B in units 10^-10.
    scale = 10**10
    err = [[-int(i == j)*T*scale for j in range(n)] for i in range(n)]
    err_rad = [0]*n
    bn = 0
    for row, b in zip(rows, B):
        h = sum(abs(x) for x in b)
        bn = max(bn, h)
        for i, v in row.items():
            m = (v.l+v.r)//2
            err[i] = [x+m*y for x, y in zip(err[i], b)]
            err_rad[i] += max(m-v.l, v.r-m)*h
    re = max(sum(map(abs, x))+r for x, r in zip(err, err_rad))
    print("right inverse, max row x 10^10 and residual x", T*scale, bn, re)
    assert bn <= 140*scale and n*re*10**5 < T*scale
    # For endpoint removal, also bound each row relative to its pressure.
    pairs = [(CORE.index(i), CORE.index(j)) for i, j in sorted(active)
             if i in CORE and j in CORE]
    assert len(w0) == len(B) and 0 < sum(w0) < 71*10**11
    for w, row in zip(w0, B):
        assert max(map(abs, row))*10**11 < 2700*scale*w
        total = sum(w0[m]*sum(abs(row[2*i+k]-row[2*j+k]) for k in (0, 1))
                    for m, (i, j) in enumerate(pairs))
        assert total < 31000*scale*w


def check_target(rows, numbers, target):
    assert len(numbers) == len(rows) and len(target) == 120
    v = [fixed(i, 10**11) for i in numbers]
    assert min(x.l for x in v)*10000 > 3*T and max(x.r for x in v) < 2*T
    b = [-t for i in CORE for t in target[i]]
    for row, a in zip(rows, v):
        for i, s in row.items():
            b[i] += a*s
    err = max(x.size() for x in b)
    print("target residual times", T, err)
    assert err*10**6 < T
    return err


def certify_forces(data, coords, active, wall, g):
    p, _, d, L, _ = coords
    f, mass = forces(data, active, p, g)
    rows = matrix(p, active, wall)
    w0, w1, w2 = data["stress"]
    certify_right(rows, active, w0)
    e = [[Z, Z] for _ in ALL]
    e[H] = [ONE, Z]
    assert 1000000000*check_target(rows, w0, e) < T
    e1 = [[e[i][k]-f[i][k]/f[R][1]/1000 for k in (0, 1)] for i in ALL]
    assert sum(w1) < 71*10**11
    check_target(rows, w1, e1)
    # In the endpoint core, the extra 87--Q contact absorbs the vertical load.
    h = TIP
    a, b, c = [diff(p[Q], p[i]) for i in (R, 87, 107)]
    v = -h/a[1]
    y, z = two(b, c, [-v*x for x in a])
    assert min(v.l, y.l, z.l, (d-v*a[0]).l) > 0
    e2 = [[Z, Z] for _ in ALL]
    e2[H] = [d, -h]
    e2[87] = [y*x for x in b]
    e2[107] = [z*x for x in c]
    check_target(rows, w2, e2)
    return mass


# Coordinate boxes in hundredths of a unit, prior to division by L.
BOXES = {
    8: (408, 417, 342, 353),
    12: (302, 317, 520, 534),
    22: (608, 616, 697, 706),
    32: (166, 218, 338, 382),
    44: (166, 218, 665, 710),
    86: (95, 111, 169, 185),
    102: (95, 111, 864, 881),
    Q: (9123, 9627, 8740, 9130),
    R: (9430, 9627, 9100, 9627)
}


def verify_pockets(p, g, mass, move, price):
    anchors = [(p[i][0].l-move, p[i][0].r+move, p[i][1].l-move, p[i][1].r+move)
               for i in CORE]
    boxes = {i: tuple(t*(T//(1000 if i in (Q, R) else 100)) for t in r)
             for i, r in BOXES.items()}
    assert set(boxes) == set(ALL)-set(CORE)
    for a, b, c, d in boxes.values():
        assert 0 < a < b and 0 < c < d and (b-a)**2+(d-c)**2 < T**2
    # Overlap of the two corner boxes is harmless. An admissible assignment of
    # the nine remaining sites to containing boxes is necessarily bijective.
    stack = [(0, 0, 10*T, anchors, -1)]
    n = 0
    inner = {i: 0 for i in LOOSE}
    coeff = {}
    for i in ALL:
        h = Z
        for j in ALL:
            if i == j:
                continue
            v = diff(p[i], p[j])
            h += ONE/dot(v, v).root()
        coeff[i] = h.r
        assert h.r < 45*T
    while stack:
        x, y, l, post, i = stack.pop()
        n += 1
        if x*10000 > 96269*T or y*10000 > 96269*T:
            continue
        new = []
        for a, b, c, d in post:
            if x > b+T or x+l < a-T or y > d+T or y+l < c-T:
                continue
            if max(b-x, x+l-a)**2+max(d-y, y+l-c)**2 < T**2:
                break
            new.append((a, b, c, d))
        else:
            if i < 0:
                i = next((j for j, (a, b, c, d) in boxes.items()
                          if a <= x and x+l <= b and c <= y and y+l <= d), -1)
            if i in (Q, R):
                continue
            if i >= 0:
                u, v = x-p[i][0].r, x+l-p[i][0].l
                a, b = y-p[i][1].r, y+l-p[i][1].l
                if max(u*u, v*v)+max(a*a, b*b) <= (T//500)**2:
                    inner[i] += 1
                    continue

                def cap(u, v, t):
                    return max(alpha*z*T+coeff[i]*z*z
                               for alpha in (t.l, t.r) for z in (u, v))
                limit = cap(u, v, g[i][0])+cap(a, b, g[i][1])
                if 100*limit+142*mass[i]*move*T < 100*price*T*T*move*(i == 8):
                    continue
            assert l % 2 == 0 and l >= T//10**10, (i, x, y, l)
            for dx in (0, l//2):
                for dy in (0, l//2):
                    stack.append((x+dx, y+dy, l//2, new, i))
    print("square subdivision", n, inner)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    data = json.loads(Path(__file__).with_name("j120_arc.json").read_text())

    def integers(x):
        if type(x) is list:
            for y in x:
                integers(y)
        else:
            assert type(x) is int
    for row in data.values():
        integers(row)
    assert len(REST) == 118 and len(set(LOOSE)) == 7 and set(LOOSE) < set(REST)
    rows = forms(data)
    active, wall, edges = frame(data, rows)
    affine = linear(rows, *certify_branch(data, edges))
    affine[1][-1].inside(-1613, -1611, 10000)
    assert max(x.size() for x in affine[1]) < 2*T
    coords = lift(affine, UU)
    p, b, d, l, dl = coords
    l.inside(962684, 962685, 10**5)
    (l-p[Q][0]).inside(4949, 4951, 10000)
    (l-p[Q][1]).inside(8688, 8690, 10000)
    (l-p[107][1]).inside(17377, 17379, 10000)
    (l-p[87][0]).inside(99997, 99999, 100000)
    (l-p[87][1]).inside(17319, 17322, 10000)
    x = diff(p[Q], p[87])
    (2*dot(x, diff(b[Q], b[87]))).inside(-176, -174, 100)
    for t, sign in ((UL, 1), (UH, -1)):
        z = lift(affine, fixed(t, UD))[0]
        x = diff(z[Q], z[87])
        assert ((dot(x, x)-1)*sign).l > 0
    s, ds, g = scores(coords, active, wall, True)
    print("score slope times", T, ds)
    ds.inside(-181, -180, 10)
    c0, c1 = lift(affine, Z), lift(affine, TIP)
    c0[-2].inside(962684341289994, 962684341289995, 10**14)
    c1[-2].inside(962684341287031, 962684341287033, 10**14)
    (ONE/c1[-2]-ONE/c0[-2]).inside(319, 321, 10**15)
    s0, s1 = (scores(c, active, wall, False)[0] for c in (c0, c1))
    s0.inside(40407490482, 40407490483, 10**7)
    s1.inside(40407487023, 40407487024, 10**7)
    print("lengths and scores times", T, c0[-2], c1[-2], s0, s1)
    mass = certify_forces(data, coords, active, wall, g)
    for radius, price in ((1, 0), (3, 90), (10, 90)):
        verify_pockets(p, g, mass, radius*(T//10**6), price)
    print("all checks passed")


if __name__ == "__main__":
    main()
