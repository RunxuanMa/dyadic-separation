"""Finite checks for RankPaths and RankPulse.  No optimizer or LP solver."""
from itertools import product
from random import Random


def step(P, D, i, j, v):
    # Outgoing from rank i-1 at time j+v.
    gain = P[i, j] - P[i-1, j+v]
    return D[i, j] - D[i-1, j+v] - v * gain


def test_dp(rng):
    grids = paths = transfers = cost_checks = 0
    for n in range(2, 9):
        width = 2*n + 2
        sites = list(product(range(n+1), range(width+2)))
        for _ in range(35):
            grids += 1
            P = {u: rng.randrange(-20, 21) for u in sites}
            D = {u: rng.randrange(-18, 19) for u in sites}
            Z = {u: 0 for u in sites}
            for i in range(1, n+1):
                for j in range(width+1):
                    Z[i, j] = min(65, *(Z[i-1, j+v] +
                                       max(0, step(P, D, i, j, v))
                                       for v in (0, 1)))
            DD = {u: D[u] - Z[u] for u in sites}
            for i, j in sites:
                if not i or j > width:
                    continue
                for v in (0, 1):
                    old = step(P, D, i, j, v)
                    new = step(P, DD, i, j, v)
                    assert min(new, 0) >= min(old, 0)
                    transfers += 1
            for end in range(1, 4):
                best = 65
                for word in product((0, 1), repeat=n):
                    paths += 1
                    j = end
                    vsum = cost = target = 0
                    for i, v in zip(range(n, 0, -1), word):
                        c = step(P, D, i, j, v)
                        cost += c
                        target += max(c, 0)
                        if v and (i == n or word[n-i-1] == 0):
                            vsum += P[i, j]
                        j += v
                        if v and (i == 1 or word[n-i+1] == 0):
                            vsum -= P[i-1, j]
                    assert cost == D[n, end] - D[0, j] - vsum
                    best = min(best, target)
                assert best == Z[n, end]
                cost_checks += 1
    return grids, paths, transfers, cost_checks


def pulse(i, j, stop):
    if i == 0:
        p = 1 if j <= stop+1 else 4
    elif i == 1:
        p = (-4 if j < 4 else -2 if j == 4 else -1 if j <= stop else 4)
    elif i == 2:
        p = (-4 if j < 4 else 1 if j < stop else 2 if j <= stop+1 else 4)
    else:
        p = -4 if j < 3 else -1 if j == 3 else 0
    d = 2 * int(j in (4, stop+1) or (i >= 2 and 4 < j < stop))
    return p, d


def scaled(i, j, stop, K):
    x, a = divmod(i, K)
    t, b = divmod(j, K)
    # H, V and the rank direction divide a square along the descending diagonal.
    if a+b <= K:
        verts = [(x, t, K-a-b), (x+1, t, a), (x, t+1, b)]
    else:
        verts = [(x+1, t+1, a+b-K), (x+1, t, K-b), (x, t+1, K-a)]
    return tuple(sum(w*pulse(k,l,stop)[idx] for k,l,w in verts if w)
                 for idx in (0,1))


def test_pulse():
    edges = forced = 0
    for stop in (6, 7, 9, 15, 31, 100):
        for K in (1, 2, 3, 5, 8, 11):
            top = (stop + 4) * K
            sites = list(product(range(3*K+1), range(top+1)))
            P, D = {}, {}
            for i, j in sites:
                P[i,j], D[i,j] = scaled(i, j, stop, K)
                if j in (0, top):
                    assert D[i,j] == 0
                if i == 0:
                    assert P[i,j] >= K
                if i == 3*K:
                    assert P[i,j] <= 0
                if i:
                    assert D[i,j] >= D[i-1,j]
                    edges += 1
                    if j < top:
                        assert step(P, D, i, j, 1) >= 0
                        edges += 1
                if j:
                    assert P[i,j] >= P[i,j-1]
                    edges += 1
            for j in range(4*K, (stop-1)*K+1):
                assert D[2*K,j] == 2*K
                forced += 1
            assert P[3*K,3*K] - D[3*K,3*K] + D[0,4*K] == K
            assert P[0,(stop+1)*K] - D[0,(stop+1)*K]+D[3*K,stop*K] == -K
    return edges, forced


if __name__ == "__main__":
    print("grids, paths, inequalities, minima", test_dp(Random(429193)))
    print("pulse edges, forced values", test_pulse())
