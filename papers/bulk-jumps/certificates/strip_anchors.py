"""Small exact regression tests for StripAnchors. No optimization packages."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from random import Random

INF = 10**6
rng = Random(9127623)


def square4(p, q):
    return (p[0]-q[0])**2 + 3*(p[1]-q[1])**2


def distances(n, edges):
    d = [[0 if i == j else INF for j in range(n)] for i in range(n)]
    for a, b in edges:
        d[a][b] = d[b][a] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = min(d[i][j], d[i][k]+d[k][j])
    return d


def construct(r, anchors, edges):
    # r is 10*(2x), with h=1/20. Check the forced rows without enumerating paths.
    n = len(r)
    d = distances(n, edges)
    z = []
    for i in range(n):
        lo = max([j-2*d[i][a] for a, (j, _) in anchors.items()] + [-INF])
        hi = min([j+2*d[i][a] for a, (j, _) in anchors.items()] + [INF])
        assert lo <= hi
        if lo == hi and lo % 2 == 0:
            rows = {k for a, (j, k) in anchors.items() if abs(lo-j) == 2*d[i][a]}
            if len(rows) > 1:
                return None
            z.append((lo, rows.pop()))
        else:
            j = min(hi, (r[i]+11)//10)
            z.append((j-(j+1) % 2, 1))
    assert all(z[a] == p for a, p in anchors.items())
    assert all(abs(10*j-r[i]) <= (11 if j % 2 else 1)
               for i, (j, k) in enumerate(z))
    if any(square4(z[i], z[j]) > 4 for i, j in edges):
        return None
    return z


def brute(n, anchors, edges):
    # Fold the j-axis at 0 and 6 to [0,6], keeping parity and all anchors.
    choices = [(j, k) for j in range(7) for k in range(j % 2, 3, 2)]
    dom = [[anchors[i]] if i in anchors else choices for i in range(n)]
    neighbors = [[] for i in range(n)]
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)

    def visit(i):
        if i == n:
            return True
        for p in dom[i]:
            if all(square4(p, z[j]) <= 4 for j in neighbors[i] if j < i):
                z[i] = p
                if visit(i+1):
                    return True
        return False

    z = [None]*n
    return visit(0)


def general():
    counts = [0, 0]
    # All graphs respecting the horizontal inequalities, including branches.
    for r in [(0, 40, 20, 20, 20), (0, 40, 20, 21, 39),
              (1, 39, 21, 19, 20), (0, 30, 10, 20, 11)]:
        aux = [(i, j) for i, j in combinations(range(5), 2) if abs(r[i]-r[j]) <= 20]
        for mask in range(1 << len(aux)):
            edges = [e for k, e in enumerate(aux) if (mask >> k) & 1]
            for rows in product(*[range(round(t/10) % 2, 3, 2) for t in r[:3]]):
                anchors = {i: (round(r[i]/10), k) for i, k in enumerate(rows)}
                ok = construct(r, anchors, edges) is not None
                assert ok == brute(5, anchors, edges)
                counts[int(ok)] += 1
    for _ in range(1200):
        n = rng.randint(5, 9)
        labels = [rng.randrange(7) for _ in range(n)]
        r = [10*j+rng.randint(-1, 1) for j in labels]
        anchors = {i: (j, rng.choice(range(j % 2, 3, 2))) for i, j in enumerate(labels)
                   if i < n-3}
        edges = [(i, j) for i, j in combinations(range(n), 2)
                 if abs(r[i]-r[j]) <= 20 and rng.random() < .65]
        ok = construct(r, anchors, edges) is not None
        assert ok == brute(n, anchors, edges)
        counts[int(ok)] += 1
    assert min(counts) > 0
    return counts


def ladders():
    # Integer-loaded horizontal paths of length 2 or 3. Compare the cut with
    # direct deletion and independent backtracking for every remaining graph.
    cases = 0
    for paths, steps in [(2, 2), (3, 2), (2, 3)]:
        stride = steps+1
        n = stride*paths
        r = [20*(i % stride) for i in range(n)]
        rails = [[(a*stride+i, a*stride+i+1) for i in range(steps)]
                 for a in range(paths)]
        for row in product([0, 2], repeat=2*paths):
            anchors = {a*stride+b*steps: (2*b*steps, row[2*a+b])
                       for a in range(paths) for b in (0, 1)}
            rungs = [(a*stride+i, (a+1)*stride+i) for a in range(paths-1)
                     for i in range(1, steps)]
            edges = sum(rails, [])+rungs
            w = {e: rng.randint(1, 9) for e in edges}
            toll = [min(w[e] for e in rail) for rail in rails]
            cross = {a for a in range(paths) if row[2*a] != row[2*a+1]}
            price = INF
            for mask in range(1 << paths):
                broken = {a for a in range(paths) if (mask >> a) & 1}
                if not cross <= broken:
                    continue
                cost = sum(toll[a] for a in broken)
                cost += sum(w[(i, j)] for i, j in rungs
                            if i//stride not in broken and j//stride not in broken
                            and row[2*(i//stride)] != row[2*(j//stride)])
                price = min(price, cost)
            best = INF
            for mask in range(1 << len(edges)):
                cost = sum(w[e] for a, e in enumerate(edges) if (mask >> a) & 1)
                if cost >= best:
                    continue
                kept = [e for a, e in enumerate(edges) if not ((mask >> a) & 1)]
                if brute(n, anchors, kept):
                    z = construct(r, anchors, kept)
                    assert z is not None and all(square4(z[i], z[j]) <= 16 for i, j in edges)
                    best = cost
            assert best == price
            cases += 1
    return cases


def root_interval(x):
    # rational enclosing interval
    den = 10**24
    t = isqrt((x.numerator*den*den)//x.denominator)
    return F(t, den), F(t+1, den)


def examples():
    lo, hi = root_interval(F(3))
    tests = 0
    for n in list(range(20, 301))+[10**4, 10**8]:
        for rung in (False, True):
            # Unit step (s,u) with u in [u0,u1].  For the rung,
            # 2*N*u+1=sqrt(3) holds by definition, so the vertical contact
            # has unit length. The resultant of the inclined contacts at
            # the peak is exactly -2u. Check the endpoint work via the
            # horizontal component and separately via edge projections.
            u0, u1 = ((lo-1)/(2*n), (hi-1)/(2*n)) if rung else (lo/n, hi/n)
            s0, s1 = root_interval(1-u1*u1)[0], root_interval(1-u0*u0)[1]
            c = n if rung else F(n, 2)
            h0, h1 = c*(1-s1), c*(1-s0)
            assert 0 < h0 <= h1 < min(F(1, 20), u0)
            assert 2*s0 > 1 and F(1, 2)-h1 > h1
            assert (n*(1+rung))*11*h0 > 1
            q = (4 if rung else 2)*s0*h0
            if rung:
                # Sum the edge projections using horizontal internal reference
                # steps and a vertical reference rung of length sqrt(3).
                assert 4*n*(s0-1)+2*u0*(lo-1) > 0
                assert (2*n+1)**2 >= (2*n)**2+3
            else:
                assert n*(s0-1)+u0*lo > 0
            assert q > 0
            tests += 1
    assert (lo-1-F(1, 10))**2/4 > F(1, 11)
    return tests


if __name__ == "__main__":
    print("ruled out / extended", general())
    print("minimum deletion vs cut", ladders())
    print("positive work examples", examples())
