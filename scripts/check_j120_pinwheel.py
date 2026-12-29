"""Exact pinwheel and first loss coefficient. Python standard library.

Only integers are used. The data specify positions, an opening witness,
the 56 rows omitted from a basis and a binary tree with dual witnesses.
See papers/square/J120-pinwheel-zh.md.
"""
from itertools import combinations
import json
from pathlib import Path

from check_j120_arc import T, I, Z, ONE, SQ, fixed, dot, diff

L = 8+SQ
ALPHA = SQ/2
SITES = range(120)
N = 240
C0 = fixed(511721, 10000)
SCALE = 10**13
H = range(32)
COORD = 29
HOT = (75, 150, 263)


def norm(d):
    return dot(d, d).root()


def algebraic(t):
    a, b, c, d = t
    return [(a+b*SQ)/2, (c+d*SQ)/2]


def disk(a, b, side):
    d = diff(b, a)
    s = dot(d, d)
    assert s.l > 0 and s.r < 4*T and abs(side) == 1
    k = ((4-s)/s).root()*side
    return [(a[0]+b[0]-k*d[1])/2, (a[1]+b[1]+k*d[0])/2]


def geometry(data):
    # Signature = index of a free origin (or -1) and a shift in Q(sqrt(3))^2.
    p, sig, units = {}, {}, set()

    def key(i, j):
        a, x = sig[i]
        b, y = sig[j]
        return a, b, tuple(diff(x, y))

    def unit(i, j):
        a, b, w = key(i, j)
        if a != b:
            return (a, b, w) in units
        u, v, x, y = w
        return u*u+x*x+3*(v*v+y*y) == 4 and u*v+x*y == 0

    for i, *t in data["lattice"]:
        assert i not in p
        p[i] = algebraic(t)
        sig[i] = (-1, t)
    assert len(p) == 92
    for row in data["forms"]:
        i, j, *t = row
        assert i not in p
        if len(t) == 4:
            p[i] = [x+y for x, y in zip(p[j], algebraic(t))]
            a, b = sig[j]
            sig[i] = a, [x+y for x, y in zip(t, b)]
        else:
            k, s = t
            p[i] = disk(p[j], p[k], s)
            sig[i] = (i, [0]*4)
            for h in (j, k):
                units.update([key(i, h), key(h, i)])
    assert set(p) == set(SITES)
    walls = []
    for i in SITES:
        a, t = sig[i]
        for k, w in enumerate(p[i]+[L-x for x in p[i]]):
            if a == -1 and t[2*(k % 2):2*(k % 2)+2] == ([0, 0] if k < 2 else [16, 2]):
                walls.append((i, k))
            else:
                assert 10*w.l > 4*T

    # The four lists in order are corner, wall sites 1..8, cap.
    chain = []
    fixed_sites = {tuple(t): i for i, (a, t) in sig.items() if a == -1}
    for r in range(4):
        line = []
        for a, b, c, d in [(2*i, 0, 0, 0) for i in range(9)]+[(16, 1, 1, 0)]:
            for _ in range(r):
                a, b, c, d = 16-c, 2-d, a, b
            line.append(fixed_sites[a, b, c, d])
        chain.append(line)
    ring = {i for line in chain for i in line}
    assert len(ring) == 40 and all(i in ring for i, _ in walls)
    pairs = set()
    for j, line in enumerate(chain):
        cy = line + [chain[(j+1) % 4][1]]
        pairs.update(tuple(sorted(t)) for t in zip(cy, cy[1:]))
        pairs.add(tuple(sorted((line[-1], chain[(j+1) % 4][0]))))

    val, g, edges = Z, [Z]*N, []
    for i, j in combinations(SITES, 2):
        d = diff(p[i], p[j])
        r = norm(d)
        if unit(i, j):
            assert r.l <= T <= r.r
            edges.append((i, j))
        else:
            assert r.l*100 > 102*T, (i, j, r)
        val += r
        for k in range(2):
            b = d[k]/(r*L)
            g[2*i+k] += b
            g[2*j+k] -= b
    assert {e for e in edges if set(e) <= ring} == pairs
    assert (len(edges), len(walls), len(pairs)) == (256, 40, 44)
    score = val/L
    print("S times", T, score)
    score.inside(41092798746207, 41092798746208, 10**10)

    # Sparse rows. The coordinates of velocities use the physical scale.
    A = []
    for i, j in edges:
        t = diff(p[i], p[j])
        A.append([(2*i+k, t[k]) for k in range(2)]+[(2*j+k, -t[k]) for k in range(2)])
    for i, k in walls:
        A.append([(2*i+k % 2, ONE if k < 2 else -ONE)])
    F = []
    for r, line in enumerate(chain):
        def rotate(x, y):
            for _ in range(r):
                x, y = -y, x
            return x, y
        for i, d in [(i, rotate(Z, ONE)) for i in line[2:8]] + [
                (line[9], rotate(-ONE/2, ALPHA)), (chain[(r+1) % 4][0], rotate(-ONE, Z))]:
            F.append([(2*i+k, d[k]) for k in range(2) if d[k].size()])
    assert len(F) == 32 and F[COORD][0][0] == 160 and F[COORD][0][1].l == T
    assert walls[263-256] == (80, 0)

    w = [Z]*N
    ip = iter(data["opening"])
    for i in SITES:
        if i not in ring:
            w[2*i:2*i+2] = [fixed(next(ip)), fixed(next(ip))]
    assert next(ip, None) is None
    for row, e in zip(A, edges):
        if e not in pairs:
            assert sum(a*w[k] for k, a in row).l > 3*T
    return p, sig, edges, walls, A, F, g


def optimum(p, sig, edges, walls, g):
    # Solve two transverse contact equations per added velocity.
    v = [[Z, Z] for _ in SITES]
    for i in (20, 31, 58, 80):
        v[i] = [ONE, Z]
    v[1] = [ONE/2, ALPHA]
    solved = set()
    for i, j, k in [(3, 1, 5), (51, 58, 62), (35, 51, 18), (8, 35, 18)]:
        (a, b), (c, d) = diff(p[i], p[j]), diff(p[i], p[k])
        h, w = dot((a, b), v[j]), dot((c, d), v[k])
        det = a*d-b*c
        v[i] = [(d*h-b*w)/det, (a*w-c*h)/det]
        solved.update(tuple(sorted((i, t))) for t in (j, k))
    assert len(solved) == 8 and solved <= set(edges)
    # All remaining equalities either use identical velocities,
    # orthogonal coordinate differences, or the two listed 60 degree turns.
    def delta(i, j, k):
        return sig[i][0] == sig[j][0] and diff(sig[i][1], sig[j][1])[2*k:2*k+2] == [0, 0]

    hot = []
    for e, (i, j) in enumerate(edges):
        if (i, j) in solved:
            continue
        if (i, j) in ((1, 6), (1, 20)):
            assert sig[i][0] == sig[j][0]
            assert diff(sig[i][1], sig[j][1]) == [0, 1, -1 if j == 6 else 1, 0]
        elif not all(a.size() == 0 or delta(i, j, k) for k, a in enumerate(diff(v[i], v[j]))):
            assert dot(diff(p[i], p[j]), diff(v[i], v[j])).l > 0
            hot.append(e)
    for h, (i, k) in enumerate(walls):
        b = v[i][k % 2]*(1 if k < 2 else -1)
        if b.size():
            assert b.l > 0
            hot.append(len(edges)+h)
    assert tuple(hot) == HOT
    assert [edges[i] for i in HOT[:2]] == [(31, 39), (58, 86)]
    c = -dot(g, [a for w in v for a in w])
    coef = c*(4+4*SQ).root()
    print("C and coefficient times", T, c, coef)
    c.inside(5117204133, 5117204134, 10**8)
    coef.inside(16916367970, 16916367972, 10**8)
    return c, v


def arc(data, p, edges, walls, g, v):
    R, b = fixed(1, 20), fixed(88, 1000)
    k = fixed(909, 100000)
    # For r <= R, (L/(L-b*r^2))^2 < 1+2*k*r^2 if r > 0.
    assert (b*L/(L-b*R*R)/(L-b*R*R)).r < k.l
    a = [fixed(y, 10**8) for y in data["arc"]]
    assert len(a) == N and dot(g, a).l*2 > 5*T
    w = [a[2*i:2*i+2] for i in SITES]
    for i in SITES:
        for j, d in enumerate(p[i]+[L-x for x in p[i]]):
            z = (1 if j < 2 else -1)*w[i][j % 2]
            if (i, j) in walls:
                assert (z+(20 if i == 80 else 0)).l > 0
            else:
                assert (d-R*(I(0, v[i][j % 2].size())+R*I(0, z.size()))).l > 0
    for i, j in combinations(SITES, 2):
        x, y, z = [diff(row[i], row[j]) for row in (p, v, w)]
        if (i, j) in edges:
            # Nonnegative linear term is known exactly from optimum().
            value = dot(y, y)/2+dot(x, z)
            if (i, j) in ((31, 39), (58, 86)):
                value += dot(x, y)/R
            assert value.l > k.r and (value+R*dot(y, z)).l > k.r
        else:
            d = dot(x, x)
            for t, u in ((y, R), (z, R*R)):
                d += 2*u*I(min(0, dot(x, t).l), 0)
            assert d.l > (1+2*k*R*R).r
    assert (fixed(41092798746207, 10**10)-C0*R+5*R*R/2).l*1000 > 4106727*T
    print("strict motion through epsilon = .00022")


def local(data, A, g):
    lam = data["local"]
    assert len(lam) == len(A) and min(lam) >= 2*10**11
    assert sum(lam[:256]) < 2732*10**12
    y = g[:]
    for w, row in zip(lam, A):
        add_scaled(y, row, fixed(w, 10**12))
    assert sum(a.size() for a in y)*10**6 < T
    assert (fixed(1, 730)-fixed(1, 10**6) -
            (4*2732+4*7140*ONE/L)*fixed(5, 10**8)).l*2000 > T
    print("isolated score maximum in physical radius 5e-8")


def main():
    data = json.loads(Path(__file__).with_name("j120_pinwheel.json").read_text())
    p, sig, edges, walls, A, F, g = geometry(data)
    c, v = optimum(p, sig, edges, walls, g)
    arc(data, p, edges, walls, g, v)
    local(data, A, g)
    sharp(data, A, F, g, c)
    price = linear(data, A, F, g)
    tree(data, price, box(data, price))


def proposed_inverse(B):
    # Fixed point elimination only proposes M. We check M B independently.
    rows = [[0]*(2*N) for _ in range(N)]
    for i, a in enumerate(B):
        for k, v in a:
            rows[i][k] = (v.l+v.r)//2
        rows[i][N+i] = T
    for i in range(N):
        k = max(range(i, N), key=lambda k: abs(rows[k][i]))
        rows[i], rows[k] = rows[k], rows[i]
        d = rows[i][i]
        r = rows[i] = [v*T//d for v in rows[i]]
        for j in range(N):
            if j != i and rows[j][i]:
                a = rows[j][i]
                rows[j] = [x-y*a//T for x, y in zip(rows[j], r)]
    return [r[N:] for r in rows]


def add_scaled(y, row, weight):
    for k, a in row:
        y[k] += a*weight


def basis(data, A):
    extra = data["other"]
    assert len(set(extra)) == len(extra) == 56 and set(extra) < set(range(len(A)))
    ids = sorted(set(range(len(A)))-set(extra))
    assert 263 in ids and 75 in extra and 150 in extra
    B = [A[j] for j in ids]
    M = proposed_inverse(B)
    assert max(sum(map(abs, row)) for row in M) < 145*T
    for j, m in enumerate(M):
        y = [Z]*N
        y[j] = fixed(-T)
        for a, w in zip(B, m):
            if w:
                add_scaled(y, a, w)
        assert 1000*sum(b.size() for b in y) < T*T
    print("inverse bound 146")
    return extra, ids, M


def sharp(data, A, F, g, c):
    y = list(g)
    for i, row in enumerate(F):
        add_scaled(y, row, c if i == COORD else 20)
    lam = data["sharp"]
    assert len(lam) == 293 and min(lam) >= 21*10**10
    for j, w in zip((j for j in range(len(A)) if j not in HOT), lam):
        add_scaled(y, A[j], fixed(w, 10**12))
    assert sum(a.size() for a in y)*10**6 < T
    print("first-order price and rank checked")


def linear(data, A, F, g):
    extra, ids, M = basis(data, A)
    cols = [[(k, v) for k, v in enumerate(a) if v] for a in zip(*M)]

    def price(a, record):
        # Certify a.q for -g.v <= C0. The omitted multipliers are given.
        # Reconstruct all others, checking the complete residual directly.
        assert len(record) == 57 and min(record) >= 0
        gamma = fixed(record[-1], SCALE)
        y = [t*gamma for t in g]
        for w, row in zip(a, F):
            if w.size():
                add_scaled(y, row, w)
        for i, w in zip(extra, record):
            if w:
                add_scaled(y, A[i], fixed(w, SCALE))
        z = [-(b.l+b.r)//2 for b in y]
        lam = [sum(x*z[k] for k, x in col)//T for col in cols]
        for i, w in zip(ids, lam):
            add_scaled(y, A[i], I(w, w))
        err = sum(b.size() for b in y)
        # Sum of basis rows applied to v <= 300 and |v|_inf <= 50000.
        return gamma*C0+I(0, 300*max(0, -min(lam))+50000*err)

    return price


def box(data, price):
    b = data["box"]
    assert len(b) == 32 and min(b) > 0 and b[COORD] == 9600
    u = [fixed(x, 10000) for x in b]
    assert len(data["axes"]) == 31
    for j, r in zip((i for i in H if i != COORD), data["axes"]):
        t = [Z]*32
        t[j] = ONE
        assert price(t, r).r < u[j].l
    return u


def unpack(items, n):
    v = [Z]*n
    for j, w in items:
        assert 0 <= j < n and w > 0 and not v[j].size()
        v[j] = fixed(w, SCALE)
    return v


def tree(data, price, hi):
    # Four normalized extreme stress patterns.
    a = [ONE, 3*SQ, fixed(3), SQ]
    steps = iter(data["tree"])
    count = maxdepth = 0
    largest = -T

    def walk(l, h, depth):
        nonlocal count, maxdepth, largest
        rec = next(steps)
        if type(rec) is int:
            j = rec
            assert j in H
            mid = (l[j]+h[j])/2
            u, b = l[:], h[:]
            u[j] = b[j] = mid
            walk(u, h, depth+1)
            walk(l, b, depth+1)
            return
        count += 1
        maxdepth = max(maxdepth, depth)
        r, t, w, v = rec
        t, w, v = unpack(t, 4), unpack(w, 32), unpack(v, 32)
        # Sum t_i*(Q_i-1) + w.(q-l) + v.(h-q) >= 0 is necessary.
        s = [sum(t[k]*a[(i-k) % 4] for k in range(4)) for i in range(4)]
        c = dot(v, h)-dot(w, l)-sum(t)
        coef = diff(w, v)
        for i in range(4):
            d = [s[i]]*6 + [s[i]/ALPHA, 4*t[i]/SQ]
            for k, b in enumerate(d):
                j = 8*i+k
                coef[j] += b*(l[j]+h[j])
                c -= b*(l[j]*h[j])
                if k < 5:
                    coef[j] -= s[i]*l[j+1]
                    coef[j+1] -= s[i]*l[j]
                    c += s[i]*(l[j]*l[j+1])
        r = price(coef, r)+c
        assert r.r < 0, (count, r)
        largest = max(largest, r.r)

    walk([Z]*32, hi, 0)
    assert next(steps, None) is None
    print("leaves", count, "max depth", maxdepth, "max residual times", T, largest)
    assert (count, maxdepth) == (488, 37) and largest*10**6 < -155*T
    # q_29 >= .96. The first-order estimate then settles the comparison.
    assert (fixed(196, 100)*400 - 6*C0*C0*fixed(4, 100)).l > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
