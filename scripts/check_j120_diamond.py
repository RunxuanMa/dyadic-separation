"""Matched packing checks for 120 sites. Run from the repository root.

Integer arithmetic and outward interval arithmetic decide the inequalities.
The algebraic roots are certified without a numerical library. The displacement
checks below use scipy for proposals only and support offline replay.
"""
from itertools import combinations
import argparse
import json
from math import isqrt, lcm
from pathlib import Path

from check_j120_arc import (T, I, Z, ONE, SQ, fixed, sym, gram, sub, dot,
                            diff, cross, two, inverse, mv)

ALL = tuple(range(120))
LBOUNDS = [(9643426471697022, 9643426471697023),
           (9643433249216800, 9643433249216801)]
SBOUNDS = [(40589408787330, 40589408787331),
           (40589937085455, 40589937085456)]


def frame(item, which):
    n = (43, 35)[which]
    den = lcm(*(d for row in item["forms"] for j, a, b, d in row))
    assert den == (84, 564)[which]
    forms = []
    for row in item["forms"]:
        r = [(0, 0)]*n
        for j, a, b, d in row:
            assert 0 <= j < n and d > 0 and den % d == 0
            r[j] = (a*(den//d), b*(den//d))
        forms.append(r)
    assert len(forms) == 241

    def pair(i, j):
        assert 0 <= i < 120 and 0 <= j < 120 and i != j
        return [sub(forms[2*i+k], forms[2*j+k]) for k in (0, 1)]

    def convert(row):
        return [(fixed(a)+b*SQ)/den for a, b in row]

    active = [pair(i, j) for i, j in item["edges"]]
    keys = {gram(e) for e in active}
    assert len(keys) == len(active) == n
    edges = {(i, j) for i, j in combinations(ALL, 2) if gram(pair(i, j)) in keys}
    walls = set()
    for i in ALL:
        for k in range(2):
            a = forms[2*i+k]
            if a == forms[-1]:
                walls.add((i, k+2))
            if all(t == (0, 0) for t in a):
                walls.add((i, k))
    assert len(edges) == (242, 249)[which] and len(walls) == 36
    vectors = [[convert(a) for a in e] for e in active]

    def system(x):
        f, jac = [], []
        for e in vectors:
            p, q = mv(e, x)
            f.append((p*p+q*q-1)/2)
            jac.append([p*r+q*s for r, s in zip(*e)])
        return f, jac

    c = [fixed(t, 10**30) for t in item["center"]]
    assert len(c) == n
    f, j0 = system(c)
    m = inverse([[x.mid_float() for x in row] for row in j0])
    z = [[fixed(round(x*10**12), 10**12) for x in row] for row in m]
    _, jac = system([x+sym(1, 10**7) for x in c])
    cols = list(zip(*jac))
    err = max(sum((dot(row, v)-int(i == j)).size()
                  for j, v in enumerate(cols)) for i, row in enumerate(z))
    assert err*100 < T and max(x.size() for x in mv(z, f))*10**25 < T
    y = mv([convert(a) for a in forms], [x+sym(1, 10**24) for x in c])
    L = y[-1]
    L.inside(*LBOUNDS[which], 10**15)
    p = [y[2*i:2*i+2] for i in ALL]
    for i in ALL:
        for k, a in enumerate(p[i]+[L-t for t in p[i]]):
            assert (i, k) in walls or a.l > 0
    g = [[Z, Z] for _ in ALL]
    h = [Z]*120
    score = Z
    for i, j in combinations(ALL, 2):
        v = diff(p[i], p[j])
        d = dot(v, v).root()
        assert (i, j) in edges or d.l > T
        score += d
        h[i] += ONE/d
        h[j] += ONE/d
        for k in (0, 1):
            g[i][k] += v[k]/d
            g[j][k] -= v[k]/d
    assert max(z.r for z in h) < 45*T
    score = score/L
    print("frame", which, "L,S times", T, L, score)
    score.inside(*SBOUNDS[which], 10**10)
    loose = set(item["loose"])
    assert len(loose) == 7 and loose < set(ALL)
    return p, L, loose, edges, walls, g


def fill(p, L, loose, edges, walls, g):
    for i in loose:
        normals = [diff(p[i], p[j]) for j in ALL if j not in loose
                   and (min(i, j), max(i, j)) in edges]
        for k, n in enumerate(((ONE, Z), (Z, ONE), (-ONE, Z), (Z, -ONE))):
            if (i, k) in walls:
                normals.append(n)
        for a, b in combinations(normals, 2):
            d = cross(a, b)
            if d.l*2 > T or d.r*2 < -T:
                u, v = two(a, b, [-x for x in g[i]])
                if u.l > 2*T and v.l > 2*T and u.r+v.r < 200*T:
                    break
        else:
            raise AssertionError(i)

    core = [(p[i][0].l, p[i][0].r, p[i][1].l, p[i][1].r) for i in ALL if i not in loose]
    cut = T//250
    rad = 49*(T//100)
    # Blocks in the square outside open exclusion disks must belong
    # to one of seven radius-.49 balls. Test the score on each block.
    stack = [(0, 0, 10*T, core, -1)]
    count = 0
    while stack:
        x, y, l, old, i = stack.pop()
        count += 1
        if x > L.r or y > L.r:
            continue
        more = []
        for a, b, c, d in old:
            if b+T < x or x+l < a-T or d+T < y or y+l < c-T:
                continue
            if max(b-x, x+l-a)**2+max(d-y, y+l-c)**2 < T*T:
                break
            more.append((a, b, c, d))
        else:
            for k in (loose if i < 0 else [i]):
                u, v = x-p[k][0].r, x+l-p[k][0].l
                a, b = y-p[k][1].r, y+l-p[k][1].l
                r2 = max(u*u, v*v)+max(a*a, b*b)
                if r2 > rad*rad:
                    continue
                i = k
                if r2 <= cut*cut:
                    break
                fx, fy = g[k]
                cost = (max(c*q for c in (fx.l, fx.r) for q in (u, v)) +
                        max(c*q for c in (fy.l, fy.r) for q in (a, b)) + 45*r2)
                if cost < 0:
                    break
            else:
                assert l % 2 == 0 and l >= T//10**9, (i, x, y, l)
                for u in (0, l//2):
                    for v in (0, l//2):
                        stack.append((x+u, y+v, l//2, more, i))
    print("free-site subdivision", count)


def trials(data):
    for (scale, coords), side, cost in zip(data,
                                          (9643433249216, 9643426471697, 9626843412870),
                                          (40592091442, 40516139556, 40400760086)):
        assert scale > 0 and len(coords) == 120
        assert all(0 <= x <= scale and 0 <= y <= scale for x, y in coords)
        dd = [(x-u)**2+(y-v)**2 for (x, y), (u, v) in combinations(coords, 2)]
        assert min(dd)*side**2 > (scale*10**12)**2
        assert sum(map(isqrt, dd))*10**7 > cost*scale
    assert len(data) == 3


def read_data():
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = json.loads(Path(__file__).with_name("j120_diamond.json").read_text())

    def check(item):
        if type(item) is list:
            for q in item:
                check(q)
        elif type(item) is dict:
            for q in item.values():
                check(q)
        else:
            assert type(item) is int

    check(data)
    return data


# All normalized coordinate bounds and transverse bounds are in units 1/F.
# Rounded unit normals use 1/D. Nonnegative multipliers use 1/PREC.
D = 10**20
F = 10**8
PREC = 10**12


def basis(s, t, v):
    return {2*a+j: b*x for a, b in ((s, 1), (t, -1)) for j, x in enumerate(v)}


def propose(rows, rhs, lower, upper, targets, denominator):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    m, n = len(rows), len(lower)
    a = np.zeros((m, n))
    for u, row in enumerate(rows):
        for j, x in row.items():
            a[u, j] = -x/denominator
    a = csr_matrix(a)
    b = np.array([-x/(F*denominator) for x in rhs])
    box = np.array([lower, upper], dtype=float).T/F
    for obj in targets:
        c = np.zeros(n)
        for j, x in obj.items():
            c[j] = -x/D
        q = linprog(c, A_ub=a, b_ub=b, bounds=box, method="highs-ds",
                    options={"presolve": False, "primal_feasibility_tolerance": 1e-8,
                             "dual_feasibility_tolerance": 1e-8})
        if not q.success:
            yield []
        else:
            yield [[j, round(-float(x)*PREC)] for j, x in enumerate(q.ineqlin.marginals)
                   if x < -1.e-13]


def dual_bound(rows, rhs, lo, hi, c, proposed, base):
    assert type(proposed) is list
    cost = 0
    residual = [0]*len(lo)
    for j, u in c.items():
        residual[j] = u*base*PREC
    for j, a in proposed:
        assert type(j) is int and 0 <= j < len(rows)
        assert type(a) is int and a >= 0
        cost -= a*rhs[j]
        for k, x in rows[j].items():
            residual[k] += a*x
    cost += sum(v*(b if v >= 0 else a) for v, a, b in zip(residual, lo, hi))
    return -((-cost)//(D*base*PREC))


def contract(info, den, rounds, src=None, dst=None):
    p, _, loose, edges, walls, _ = info
    posts = [i for i in ALL if i not in loose]
    directions, tangents = [], []
    for i, j in sorted(edges):
        if i in loose or j in loose:
            continue
        s, t = posts.index(i), posts.index(j)
        v = diff(p[i], p[j])
        x, y = [a.l*D//T for a in v]
        for z, a in zip((x, y), v):
            assert z*T <= a.l*D <= a.r*D <= (z+2)*T
        directions.append(basis(s, t, (x, y)))
        tangents.append(basis(s, t, (-y, x)))
    m, n = len(tangents), 2*len(posts)
    assert n == 226 and den >= 100
    lower, upper = [-F]*n, [F]*n
    for i, k in walls:
        if i in posts:
            j = 2*posts.index(i)+k % 2
            if k < 2:
                lower[j] = 0
            else:
                upper[j] = 0
    initial_lo, initial_hi = lower[:], upper[:]

    def bound(target, sign):
        value = sum(max(sign*x*initial_lo[j], sign*x*initial_hi[j])
                    for j, x in target.items())
        return -((-value)//D)

    for tangent in tangents:
        upper.append(bound(tangent, 1))
        lower.append(-bound(tangent, -1))
    objects = [{i: D} for i in range(n)]+tangents
    targets = objects+[{j: -x for j, x in obj.items()} for obj in objects]
    K = 1000*den
    for step in range(rounds):
        rows, rhs = [], []
        for i, (a, b) in enumerate(zip(directions, tangents)):
            u, v = lower[n+i], upper[n+i]
            rows.append({j: K*F*a[j]+501*(u+v)*b[j] for j in a})
            rhs.append(501*u*v*D-10*K*F*F)
        lo, hi = lower[:n], upper[:n]
        if src:
            proposals = (json.loads(src.readline()) for _ in targets)
        else:
            proposals = propose(rows, rhs, lo, hi, targets, K*F*D)
        limits = []
        for c, lam in zip(targets, proposals):
            if dst:
                print(json.dumps(lam, separators=(",", ":")), file=dst)
            limits.append(dual_bound(rows, rhs, lo, hi, c, lam, K*F))
        assert len(limits) == 2*(n+m) and min(limits) >= 0
        plus, minus = limits[:n+m], limits[n+m:]
        blocked = sum(t >= b > 0 or -s <= a < 0
                      for a, b, t, s in zip(lower, upper, plus, minus))
        print("radius 1/%d" % den, "round", step+1, "unresolved", blocked,
              "max new coordinate /", F, max(plus[:n]+minus[:n]), flush=True)
        if not blocked:
            return
        for i, (s, t) in enumerate(zip(minus, plus)):
            lower[i] = max(lower[i], -max(1000, s))
            upper[i] = min(upper[i], max(1000, t))
        assert all(lower[i] <= 0 <= upper[i] and
                   (lower[i] == 0) == (initial_lo[i] == 0) and
                   (upper[i] == 0) == (initial_hi[i] == 0) for i in range(n))
    raise AssertionError("no contraction certificate")


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", help="write new dual proposals to a gzip file")
    mode.add_argument("--replay", help="read saved proposals instead of using scipy")
    opt = parser.parse_args()
    from contextlib import ExitStack
    import gzip
    data = read_data()
    trials(data["trials"])
    assert len(data["frames"]) == 2
    with ExitStack() as stack:
        src = stack.enter_context(gzip.open(opt.replay, "rt")) if opt.replay else None
        dst = stack.enter_context(gzip.open(opt.save, "xt")) if opt.save else None
        for i, a in enumerate(data["frames"]):
            info = frame(a, i)
            fill(*info)
            contract(info, (10000, 1000)[i], 10, src, dst)
        if src:
            assert not src.read()
    print("both assemblies and all trials verified")


if __name__ == "__main__":
    main()
