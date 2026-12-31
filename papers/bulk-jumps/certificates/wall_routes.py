"""Finite tests of WallRoutes and the constants in WingDiamond, using integers."""
from fractions import Fraction as F
from itertools import product
import random


def grid(T, X, parity):
    # h=1 in the integer coordinates (x,j), w=j-T/2.
    return {(x, j) for j in range(T + 1)
            for x in range((parity-j) % 2, X+4, 2)}


def paths_and_edges(T, X, parity):
    vertices = grid(T, X, parity)
    nodes = {p for p in vertices
             if p[1] not in (0, T) and 2*p[0]+abs(2*p[1]-T) <= 2*X}
    edges = [(p, (x+e, j+1), e) for p in vertices
             for x, j in [p] for e in (-1, 1) if (x+e, j+1) in vertices]
    succ = {p: [] for p in vertices}
    for p, q, e in edges:
        succ[p].append((q, e))

    def suffix(q):
        if q not in nodes:
            yield ()
            return
        for r, e in succ[q]:
            for route in suffix(r):
                yield ((q, r, e),) + route

    paths = [((p, q, e),) + tail for p, q, e in edges
             if p not in nodes and q in nodes for tail in suffix(q)]
    return vertices, nodes, edges, paths


def check_field(T, X, parity, c, reserve, rng, kind):
    vertices, nodes, edges, paths = paths_and_edges(T, X, parity)
    # c in quarters. Begin with a compressing field, a cone, or both.
    u, v = {}, {}
    for x, j in vertices:
        u[x, j] = x if 0 < j < T and kind != 0 else 0
        v[x, j] = (-j-x*(j == 0)+x*(j == T)) if kind != 0 else 0
    if kind != 1:
        for _ in range(4):
            x0 = rng.randrange(0, X+2)
            t = rng.randrange(-4, T)
            for x, j in vertices:
                v[x, j] += 2 * (abs(x-x0) <= j-t)
    assert all(v[q]-v[p]+e*(u[q]-u[p]) >= 0 for p, q, e in edges)
    assert all(u[x, j] <= u[x+2, j] for x, j in vertices
               if (x+2, j) in vertices)
    forbidden = 0
    for path in paths:
        p, r = path[0][0], path[-1][1]
        s = sum(v[q]-v[b]+e*(u[q]-u[b]) for b, q, e in path)
        gap = v[p]+path[0][-1]*u[p] - (v[r]+path[-1][-1]*u[r])
        turns = sum((f-e)*u[q] for (_, q, e), (_, _, f) in zip(path, path[1:]))
        assert s == -gap-turns and s >= 0
        if gap > 0:
            assert p[1] == 0 and r[1] == T and p[0]+r[0] < T
            if (4-c)*gap > 8*reserve+c*s:
                forbidden += 1
    # Independent lower and upper recursions on every edge.
    new_u = {p: u[p]*(c if p in nodes else 4) for p in vertices}
    trial = {(x, j): 4*(v[x, j]+reserve*((j == T)-(j == 0)))
             for x, j in vertices-nodes}
    low, high = trial.copy(), trial.copy()
    for j in range(1, T):
        for p, q, e in edges:
            if q in nodes and q[1] == j:
                low[q] = max(low.get(q, -10**10), low[p]+e*(new_u[p]-new_u[q]))
            if p in nodes and p[1] == T-j:
                high[p] = min(high.get(p, 10**10), high[q]+e*(new_u[q]-new_u[p]))
    arg = {p: (low[p] if 2*p[1] <= T else high[p]) for p in vertices}
    ok = all(arg[q]-arg[p]+e*(new_u[q]-new_u[p]) >= 0 for p, q, e in edges)
    assert ok == (forbidden == 0)
    assert all(new_u[x, j] <= new_u[x+2, j] for x, j in vertices
               if (x+2, j) in vertices)
    for x, j in nodes:
        k = min(j, T-j)
        prefix = range(1, j) if 2*j <= T else range(j+1, T)
        Hk = 16*sum(max(u[i, t] for i in range(2*T)
                        if (i, t) in vertices and 2*i <= 3*T) for t in prefix)
        assert (arg[x, j]-4*v[x, j])*(1 if 2*j <= T else -1)*k <= (
            (4-c)*(u[x, j]*k + Hk*(x < k)))
    return len(paths), forbidden


def folded():
    count = 0
    for k in range(2, 65):
        for x0 in range(k):
            for x in range((k-x0) % 2, k-x0, 2):
                count += 1
                z = (k-x-x0)//2
                p, q = x+z, x0+z
                if 4*x >= k:
                    runs = [(b, -q, p-b) for b in range(z, z+x+1)]
                elif 4*x0 >= k:
                    runs = [(b-q, p, -b) for b in range(z, z+x0+1)]
                else:
                    runs = [(-x0, b, -b, z-b, b-z, x) for b in range(z+1)]
                weight = [0]*(k+1)
                for run in runs:
                    i, j, prev = x0, 0, 0
                    for dx in run:
                        if not dx:
                            continue
                        if prev > 0 > dx:
                            weight[j] += 2
                        i += dx
                        j += abs(dx)
                        assert 0 <= i <= 2*k
                        prev = dx
                    assert (i, j) == (x, k)
                assert max(weight)*k <= 16*len(runs)
    return count


def peak():
    count = 0
    for T in range(4, 69):
        for x0 in range(T):
            for x1 in range((T-x0) % 2, T-x0, 2):
                for j in range(1, T):
                    if abs(2*j-T) > x0+x1:
                        continue
                    p = min(x0+j, x1+T-j)
                    assert p < T and (p-x0-j) % 2 == (p-x1-T+j) % 2 == 0
                    assert p >= max(abs(x0-j), abs(x1-T+j))
                    count += 1
    return count


def constants():
    assert 1/F("1.415")-F(".017") > F(".68")
    assert F("1.415")**2 > 2
    assert F(".8")**2 > F(".52") * F("1.107")**2
    s = F("1.73")
    assert s*s < 3 < F("1.74")**2
    assert s*(F("1.09")-F("2.02")/F("1.96")) > F(".08")
    a = F(".00162")
    assert s*(F(".68")/4-2*a) > F(".27")
    assert s*(F(".68")-20*a) > F(".08")
    assert 2*F("1.74")*a*32*(a+F(".00001"))*9 < F(".004")


if __name__ == "__main__":
    rng = random.Random(473)
    constants()
    cases = list(product(range(4, 9), (0, 1), (0, 1, 3), (0, 1), range(3)))
    tests = [check_field(T, 4*T+8, p, c, z, rng, k) for T, p, c, z, k in cases]
    print("fields", len(tests), "paths", sum(i for i, j in tests),
          "violations", sum(j for i, j in tests))
    assert any(j for i, j in tests) and any(j == 0 for i, j in tests)
    print("folded pairs", folded(), "midpoint tests", peak(), "OK")
