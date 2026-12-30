"""Three indispensable positions around the 113-site assembly A.

Use Python 3.11 and SciPy 1.17.0 for proposals, or --replay a saved
gzip file with the standard library. See J120-completion-zh.md.
All acceptance decisions use integers.
"""
import argparse
import gzip
import json
from contextlib import ExitStack
from itertools import combinations
from pathlib import Path

import check_j120_diamond as diamond
from check_j120_arc import T, diff, dot, fixed

F = 10**15
D = 10**20
Q = 10**11
P = 10**13
R = 142*F//10000
N = 240
EXTRA = {17: 30, 35: 30, 104: 40}
ALL = range(120)


def ceil(a, b):
    return -(-a//b)


def radius(i):
    return EXTRA[i]*F//1000 if i in EXTRA else R


def fill(info):
    p, L, loose = info[:3]
    assert loose == {17, 19, 35, 42, 69, 86, 104}
    assert L.r*147*F < T*100000*R
    core = [(x, y) for i, (x, y) in enumerate(p) if i not in loose]
    margin = T*R//F
    stack = [(0, 0, 10*T, core)]
    count = 0
    while stack:
        x, y, d, old = stack.pop()
        count += 1
        if x > L.r or y > L.r:
            continue
        a, b = min(L.r, x+d), min(L.r, y+d)
        more = []
        for u, v in old:
            if (x-u.r > T+margin or u.l-a > T+margin or
                    y-v.r > T+margin or v.l-b > T+margin):
                continue
            h = max(u.r-x, a-u.l)+margin
            k = max(v.r-y, b-v.l)+margin
            if h*h+k*k < T*T:
                break
            more.append((u, v))
        else:
            for i in loose:
                u, v = p[i]
                h, k = max(u.r-x, a-u.l), max(v.r-y, b-v.l)
                if i in EXTRA:
                    if max(h, k)*F <= radius(i)*T:
                        break
                elif 10000*(h*h+k*k) <= 49**2*T*T:
                    break
            else:
                assert d*10**7 > T and d % 2 == 0
                for i in (x, x+d//2):
                    for j in (y, y+d//2):
                        stack.append((i, j, d//2, more))
    print("unmatched sites", count, flush=True)


def cover(coords, scale, L, cap):
    # Centers are divided by scale. The coordinates of the tested squares
    # use a second dyadic denominator.
    unit = 2**20
    right = (cap*unit*T*scale)**2
    factor = (10000*L.r)**2
    more = [(x*unit, y*unit) for x, y in coords]
    stack = [(0, 0, unit*scale, more)]
    count = 0
    while stack:
        x, y, d, old = stack.pop()
        count += 1
        new = []
        for a, b in old:
            u = max(x-a, a-x-d, 0)
            v = max(y-b, b-y-d, 0)
            if (u*u+v*v)*factor >= right:
                continue
            u = max(a-x, x+d-a)
            v = max(b-y, y+d-b)
            if (u*u+v*v)*factor < right:
                break
            new.append((a, b))
        else:
            assert d >= 2*scale
            for i in (x, x+d//2):
                for j in (y, y+d//2):
                    stack.append((i, j, d//2, new))
    print("cover", cap, count)


def examples(info, other):
    p, L, loose = info[:3]
    q, M = other[:2]
    assert all((u/L-v/M).size()*100000 < 147*T
               for i in ALL for u, v in zip(p[i], q[i]))
    data = json.loads(Path(__file__).with_name("j120_completion.json").read_text())
    scale = 10**10
    assert len(data) == 3
    for j, coords in zip(sorted(EXTRA), data):
        assert len(coords) == 119
        indices = [i for i in ALL if i != j]
        for i, pair in zip(indices, coords):
            assert len(pair) == 2
            for x, v in zip(pair, p[i]):
                assert type(x) is int and 0 <= x <= scale
                assert (fixed(x, scale)-v/L).size()*100000 < 147*T
        m = min((a-u)**2+(b-v)**2 for (a, b), (u, v) in combinations(coords, 2))
        assert m*(10**7*L.l)**2 > ((10**7+6)*T*scale)**2
        print("119 sites without", j, m, flush=True)
        cover(coords, scale, L, {17: 9971, 35: 9930, 104: 9896}[j])


def add(dest, row, weight):
    for i, x in row.items():
        dest[i] = dest.get(i, 0)+x*weight


def support(row, lo, hi):
    return sum(max(lo[i]*x, hi[i]*x) for i, x in row.items())


class Packing:
    def __init__(self, info):
        p, L, loose = info[:3]
        self.posts = [i for i in ALL if i not in loose]
        indices = [i for i in ALL if i not in loose or i in EXTRA]
        lo, hi = [0]*N, [0]*N
        for i in indices:
            r = radius(i)
            for j, u in enumerate(p[i]):
                lo[2*i+j] = max(-r, -(u.r*F//T+1))
                hi[2*i+j] = min(r, (L.r-u.l)*F//T+1)
        for i, k in info[4]:
            if k < 2:
                lo[2*i+k] = 0
            else:
                hi[2*i+k-2] = 0
        self.lo, self.hi = lo, hi
        self.width = [max(-a, b) for a, b in zip(lo, hi)]
        assert sum(self.width) < D and max(self.width)*100 <= 4*F
        self.g, self.a, self.t, self.edges = [], [], [], []
        for i, j in combinations(indices, 2):
            d = diff(p[i], p[j])
            def gap(a, k):
                return max(0, a.l*F//T+lo[2*i+k]-hi[2*j+k],
                           (-a.r*F)//T+lo[2*j+k]-hi[2*i+k])
            if sum(gap(v, k)**2 for k, v in enumerate(d)) > F*F:
                continue
            length = dot(d, d).root()
            g = ceil(F*(length.r-T), T)+1
            assert g >= 0
            u = [v/length for v in d]
            x, y = [v.l*D//T for v in u]
            assert all(c*T <= v.l*D <= v.r*D <= (c+2)*T for c, v in zip((x, y), u))
            self.g.append(g)
            self.a.append(diamond.basis(i, j, (x, y)))
            self.t.append(diamond.basis(i, j, (y, -x)))
            self.edges.append((i, j))
        self.m = len(self.g)
        self.L = [-ceil(support({i: -x for i, x in v.items()}, lo, hi), D) for v in self.t]
        self.H = [ceil(support(v, lo, hi), D) for v in self.t]
        assert max(max(self.H), -min(self.L))*100 < 11*F
        for sign, gap in ((1, [-u for u in lo]), (-1, hi)):
            self.a.extend({i: sign*D} for i in range(N))
            self.g.extend(gap)
        print("contact candidates", self.m, flush=True)

    def decompose(self, multipliers):
        assert len(multipliers) == self.m
        self.split, self.error = [], []
        for v, terms in zip(self.t, multipliers):
            err = {i: Q*x for i, x in v.items()}
            for j, u in terms:
                assert type(j) is int and type(u) is int and 0 <= j < len(self.a)
                add(err, self.a[j], -u)
            self.error.append(ceil(sum(self.width[i]*abs(x) for i, x in err.items()), Q*D))
            self.split.append(terms)

    def planes(self):
        # Rows have the form row.w/D + gap >= 0 for w = F*(L_A*Y-P).
        # First append ordinary chords, then the signed decompositions.
        a = self.a
        m = self.m
        den = 1000*F
        u, c = [], []
        for l, h, t in zip(self.L, self.H, self.t):
            assert l <= 0 <= h
            u.append({i: x*502*(l+h)//den for i, x in t.items()})
            c.append(ceil(-502*l*h, den)+1)
        rows, gaps = [], []
        for i in range(m):
            b = a[i].copy()
            add(b, u[i], 1)
            rows.append(b)
            gaps.append(self.g[i]+c[i])
        for i in range(m):
            l, h = self.L[i], self.H[i]
            b = {}
            # The term z counts the constant part before multiplying
            # by 502/(1000*F*Q). Signed weights here have denominator Q.
            z = Q*max(h, -l)*self.error[i]
            for j, w in self.split[i]:
                add(b, a[j], (h*w if w >= 0 else l*w))
                q = (h-l)*abs(w)
                z += q*self.g[j]
                if j < m:
                    z += q*c[j]
                    add(b, u[j], q)
            b = {j: x*502//(den*Q) for j, x in b.items()}
            add(b, a[i], 1)
            rows.append(b)
            gaps.append(self.g[i]+ceil(502*z, den*Q)+1)
        return rows, gaps

    def apply(self, rows, gaps, active, coordinate, weights):
        assert type(coordinate) is bool
        assert all(type(j) is int and 0 <= j < self.m for j in active)
        order = list(range(self.m))+[self.m+j for j in active]
        targets = [{2*i+j: D} for i in self.posts for j in (0, 1)] if coordinate else self.t
        assert len(weights) == 2*len(targets)
        bounds = []
        for i, terms in enumerate(weights):
            cost = 0
            res = {k: (1-2*(i % 2))*x*P for k, x in targets[i//2].items()}
            for j, w in terms:
                assert type(j) is int and 0 <= j < len(order)
                assert type(w) is int and w >= 0
                q = order[j]
                cost += w*gaps[q]
                add(res, rows[q], w)
            bound = ceil(cost*D+support(res, self.lo, self.hi), D*P)
            assert bound >= 0
            bounds.append(bound)
        if coordinate:
            print("core coordinate bound", max(bounds), "/", F, flush=True)
            return max(bounds)*100000 < 9*F
        for i in range(self.m):
            self.L[i] = max(self.L[i], -bounds[2*i+1])
            self.H[i] = min(self.H[i], bounds[2*i])
        return False


class LP:
    # No solver status, primal value or nominal tolerance is trusted.
    def __init__(self, a, b, lo, hi):
        import numpy as np
        from scipy.optimize._highspy._core import _Highs
        from scipy.sparse import csr_matrix
        h = _Highs()
        h.setOptionValue('output_flag', False)
        h.setOptionValue('presolve', 'off')
        h.setOptionValue('threads', 1)
        h.setOptionValue('simplex_strategy', 4)
        h.setOptionValue('simplex_iteration_limit', 1100)
        h.setOptionValue('primal_feasibility_tolerance', 5.e-8)
        h.setOptionValue('dual_feasibility_tolerance', 3.e-8)
        h.addVars(len(lo), lo, hi)
        z = csr_matrix(a)
        h.addRows(len(b), b, np.full(len(b), np.inf), z.nnz, z.indptr, z.indices, z.data)
        self.h = h
        self.cost = np.zeros(len(lo))
        self.m = len(b)

    def maximize(self, v):
        import numpy as np
        from scipy.optimize._highspy._core import HighsModelStatus
        i = np.flatnonzero(self.cost != v)
        h = self.h
        h.changeColsCost(len(i), i, -v[i])
        self.cost = v
        for k in (4, 1):
            h.setOptionValue("simplex_strategy", k)
            h.run()
            if h.getModelStatus() == HighsModelStatus.kOptimal:
                sol = h.getSolution()
                return np.maximum(sol.row_dual, 0.), np.array(sol.col_value)
            h.clearSolver()
        return np.zeros(self.m), np.zeros(len(v))


def proposal(data, m):
    if data is not None:
        y = json.loads(data.readline())
        assert type(y) is list
        return y
    return m()


def dense(rows):
    import numpy as np
    a = np.zeros((len(rows), N))
    for i, row in enumerate(rows):
        for j, q in row.items():
            a[i, j] = q/D
    return a


def sparse(v, denominator):
    return [[int(i), round(float(v[i])*denominator)] for i in (abs(v) >= .5/denominator).nonzero()[0]]


def represent(p):
    import numpy as np
    a = dense(p.a)
    w = np.array(p.g)/R+.03*R/F
    lp = LP(np.vstack([a, -a]), np.r_[-w, -w], np.full(N, -1.e3), np.full(N, 1.e3))
    out = []
    for t in dense(p.t):
        y, _ = lp.maximize(t)
        a, b = np.split(y, 2)
        out.append(sparse(b-a, Q))
    return out


def choose(p, rows, gaps, j):
    import numpy as np
    a = dense(rows)
    b = -np.array(gaps)/R
    m = p.m
    lo, hi = np.array(p.lo)/R, np.array(p.hi)/R

    def solve(idx):
        lp = LP(np.c_[a[idx], -np.ones(len(idx))], b[idx], np.r_[lo, -1.], np.r_[hi, 1.])
        y, z = lp.maximize(np.r_[np.zeros(N), 1.])
        return y, z[:-1]

    simple = np.arange(m)
    y, z = solve(simple)
    support = []
    delta = a[:m]-a[m:]
    off = b[m:]-b[:m]
    if j < 18:
        cand = np.flatnonzero((off > -.03*abs(b[:m])) & (np.array(p.g[:m]) < F/20000))
        sy, _ = solve(np.r_[simple, m+cand])
        w = np.zeros(m)
        w[cand] = sy[m:]*np.maximum(off[cand], off[cand]+delta[cand]@z)
        for count in range(4):
            val = y[:m]*np.maximum(off+delta@z, 0.)+w
            new = [int(i) for i in np.argsort(-val)
                   if i not in support and val[i] > 1.e-12 and p.L[i] < 0 < p.H[i]][:5]
            if not new:
                break
            support.extend(new)
            y, z = solve(np.r_[simple, m+np.array(support)])
    take = simple.tolist()+[i+m for i in support]
    coord = j >= 16 and j % 2 == 0
    if coord:
        targets = np.eye(N)[[2*i+k for i in p.posts for k in (0, 1)]]
    else:
        targets = dense(p.t)
    lp = LP(a[take], b[take], lo, hi)
    weights = [sparse(lp.maximize(s*t)[0], P) for t in targets for s in (1, -1)]
    return [support, coord, weights]


def run(src, dst):
    from time import monotonic
    start = monotonic()

    def get(f):
        z = proposal(src, f)
        if dst:
            print(json.dumps(z, separators=(',', ':')), file=dst, flush=True)
        return z

    data = diamond.read_data()
    info, other = [diamond.frame(item, i) for i, item in enumerate(data["frames"])]
    fill(info)
    examples(info, other)
    p = Packing(info)
    p.decompose(get(lambda: represent(p)))
    for j in range(32):
        rows, gaps = p.planes()
        mask, coord, weights = get(lambda: choose(p, rows, gaps, j))
        done = p.apply(rows, gaps, mask, coord, weights)
        print(j, "cuts", len(mask), "span", sum(p.H)-sum(p.L), "time",
              round(monotonic()-start, 2), flush=True)
        if done:
            if src:
                assert not src.read()
            return
    raise AssertionError("no coordinate contraction")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save")
    mode.add_argument("--replay")
    args = parser.parse_args()
    with ExitStack() as stack:
        src = stack.enter_context(gzip.open(args.replay, "rt")) if args.replay else None
        dst = stack.enter_context(gzip.open(args.save, "xt", compresslevel=1)) if args.save else None
        run(src, dst)
    print("completed")
