"""Exact support interpolation and deletion checks for NestedFaces and FaceDepth.

On a quadrant with coordinate normals a,b the homogeneous version of
the sine kernel times the edge length is min(x*n_y, y*n_x), where n
is the unnormalized outward normal and the test vector is (x,y).
Only integer arithmetic and rational matrix ranks are used.
"""
from itertools import combinations, product
from random import Random
from sympy import Matrix, zeros


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def hull(S):
    def half(T):
        L = []
        for p in T:
            while len(L) >= 2 and det(sub(L[-1], L[-2]), sub(p, L[-1])) <= 0:
                L.pop()
            L.append(p)
        return L[:-1]
    T = sorted(S)
    return half(T) + half(reversed(T))


def rot(p):
    return -p[1], p[0]


def normals(P):
    # P is counterclockwise.
    return [rot(sub(a, b)) for a, b in zip(P, P[1:]+P[:1])]


def support(P, x, y):
    return max(a*x+b*y for a, b in P)


def check(P, Q):
    total = 0
    for _ in range(4):
        hx = support(P, 1, 0)-support(Q, 1, 0)
        hy = support(P, 0, 1)-support(Q, 0, 1)
        assert min(hx, hy) >= 0
        N = [[(a, b) for a, b in normals(T) if min(a, b) > 0] for T in (P, Q)]
        for x, y in [(0, 1), (1, 0), (1, 1), (7, 5), (1, 11), (23, 1)] + N[0] + N[1]:
            cost = [sum(min(x*b, y*a) for a, b in L) for L in N]
            diff = support(P, x, y)-support(Q, x, y)
            assert diff == x*hx + y*hy - cost[0] + cost[1] and diff >= 0
            assert diff <= max(x, y)*(hx + hy + sum(min(a, b) for a, b in N[1]))
            total += 1
        P, Q = [rot(p) for p in P], [rot(q) for q in Q]
    return total


def cell_tests():
    grid = list(product(range(3), repeat=2))
    count = total = 0
    for assignment in product(range(3), repeat=9):
        P, Q = [hull(p for p, r in zip(grid, assignment) if r >= c) for c in [1, 2]]
        if len(Q) >= 3:
            total += check(P, Q)
            count += 1
    rng = Random(410267)
    for _ in range(1000):
        S = {(rng.randint(-25, 25), rng.randint(-25, 25)) for _ in range(60)}
        T = {p for p in sorted(S) if rng.randrange(3)}
        total += check(hull(S), hull(T))
        count += 1
    # Exact square to diamond. Old quadrant costs and cardinal drops vanish.
    P = [(-1, -1), (1, -1), (1, 1), (-1, 1)]
    Q = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    assert support(P, 1, 1)-support(Q, 1, 1) == 1
    assert not any(min(a, b) > 0 for a, b in normals(P))
    print(f"{count} nested pairs, {total} exact quadrant identities")


def grid_tests(m):
    # Input all vertical chains, one horizontal chain, and their end walls.
    # There are additional geometric contacts not selected as input.
    X = list(product(range(m+1), repeat=2))
    r = m//2
    edges = [(i, j) for i, j in combinations(range(len(X)), 2)
             if sub(X[j], X[i]) == (0, 1) or
             (sub(X[j], X[i]) == (1, 0) and X[i][1] == r)]
    walls = [(i, a) for i, p in enumerate(X) for a in [0, 1]
             if p[a] in (0, m) and (a or p[1] == r)]
    sizes = []
    for stage in range(2):
        if stage == 1:
            # The previous vertical wall rows are still present but have
            # a simultaneous strict witness, moving just those labels inward.
            assert all(X[i][1] != r for i, a in walls if a == 1)
            assert all(X[i][1] == X[j][1] == r for i, j in edges)
            walls = [(i, a) for i, a in walls if a == 0]
        R = zeros(len(edges)+len(walls), 2*len(X))
        for h, (i, j) in enumerate(edges):
            a = int(X[i][0] == X[j][0])
            R[h, 2*i+a], R[h, 2*j+a] = -1, 1
        for h, (i, a) in enumerate(walls, len(edges)):
            R[h, 2*i+a] = 1 if X[i][a] == 0 else -1
        assert Matrix.ones(1, R.rows)*R == zeros(1, R.cols)
        V = R.nullspace()
        sizes.append((len(edges), len(V)))
        edges = [(i, j) for i, j in edges if all(
            v[2*i+a] == v[2*j+a] for v in V for a in [0, 1])]
        assert len(edges) == (m if not stage else 0)
    assert sizes == [(m*(m+2), m*(m+1)), (m, (m+1)*(2*m+1))]


if __name__ == "__main__":
    cell_tests()
    for m in range(2, 13):
        grid_tests(m)
    print("11 square sublists of depth two, ending in axial support")
