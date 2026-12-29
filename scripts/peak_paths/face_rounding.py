"""Finite arithmetic for FaceRounding.md. Uses only rational comparisons."""

from fractions import Fraction as F
from itertools import combinations
from random import Random

assert __debug__


def rotation_trials(rng):
    grids = roots = checks = cap = 0
    for b, h in ((5, 4), (19, 12), (47, 28), (61, 36)):
        M, k = b, h
        for j in range(1, 17):
            M, k = 2*M+3*k, M+2*k
            if j < 7:
                continue
            N = 2*M*k
            T = 2*k*pow(k, -1, M)-1
            assert T*T % N == 1
            grids += 1
            n = 16
            while True:
                z = sorted(i*T % N for i in range(n))
                if 32*max(t-s for s, t in zip(z, z[1:]+[N])) < N:
                    break
                n *= 2
                assert n <= 65536
            cap = max(cap, n)
            for _ in range(100):
                P = [0]
                L = [0]
                I = [0]
                targets = [0]
                for _ in range(3):
                    # A shift in sevenths and an angular target in units 1/N.
                    q, a = rng.randrange(-7*k, 7*k), rng.randrange(-N, N)
                    for p in range(q//7, q//7+n):
                        m = (T*p-a+N//2)//N
                        if 64*abs(T*p-N*m-a) < N:
                            break
                    else:
                        raise AssertionError("net")
                    assert abs(7*p-q) <= 7*n
                    roots += 1
                    for signal in (1, -1, 1):
                        P.append(signal*p)
                        L.append(signal*m)
                        I.append(signal*(T*p-N*m))
                        targets.append(signal*a)
                for i, t in enumerate(targets):
                    assert I[i] == T*P[i]-N*L[i] and 64*abs(I[i]-t) < N
                for j0 in range(1, len(P), 3):
                    for u in (P, L, I):
                        assert u[0] == u[j0]+u[j0+1] == u[j0]-u[j0+2] == 0
                        checks += 1
    print("grids, root shifts, signed tests, max net size:", grids, roots, checks, cap)


def solve(rows, diag, center):
    # Rows stand for ax+by <= c. Test all zero, one and two active rows.
    X, Y = center
    A, B = diag
    candidates = [center]
    for a, b, c in rows:
        t = (a*X+b*Y-c)/F(B*a*a+A*b*b)
        candidates.append((X-t*B*a, Y-t*A*b))
    for (a, b, c), (d, e, f) in combinations(rows, 2):
        det = a*e-b*d
        if det:
            candidates.append((F(c*e-b*f, det), F(f*a-c*d, det)))
    return min((A*(x-X)**2+B*(y-Y)**2, (x, y)) for x, y in candidates
               if all(a*x+b*y <= c for a, b, c in rows))


def quadratic_trials(rng):
    solves = chords = normal = 0
    for _ in range(25):
        A, B = rng.randint(1, 5), rng.randint(1, 5)
        X, Y = rng.randint(-4, 4), rng.randint(-4, 4)
        u, v = rng.randint(1, 3), rng.randint(-3, 3)
        rows = [(1, 0, 7), (-1, 0, 7), (0, 1, 7), (0, -1, 7),
                (1, -1, rng.randint(1, 6)), (1, 1, rng.randint(1, 6))]
        _, (x, y) = solve(rows, (A, B), (X, Y))
        start = u*x+v*y
        # All vertices are half-integral for these normals.
        grid = [(F(a, 2), F(b, 2)) for a in range(-14, 15) for b in range(-14, 15)
                if all(i*a+j*b <= 2*c for i, j, c in rows)]
        end = max(u*i+v*j for i, j in grid)
        if start == end:
            continue
        path = []
        for l in range(21):
            s = start+(end-start)*l/20
            cost, (a, b) = solve(rows+[(-u, -v, -s)], (A, B), (X, Y))
            assert u*a+v*b == s
            solves += 1
            for i, j in grid:
                if u*i+v*j >= s:
                    assert A*(a-X)*(i-a)+B*(b-Y)*(j-b) >= 0
                    normal += 1
            path.append((s, cost))
        for (s, i), (t, j), (r, l) in combinations(path, 3):
            assert i < j < l
            assert ((r-t)*i+(t-s)*l)/(r-s)-j >= (t-s)*(r-t)/(u*u+v*v)
            chords += 1
    print("quadratic sections, half-grid directions, three-point tests:",
          solves, normal, chords)


if __name__ == "__main__":
    rng = Random(861606)
    rotation_trials(rng)
    quadratic_trials(rng)
