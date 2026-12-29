"""Rational tests of the wall-flow identity, changes of direction, score scales.

The arches test equilibrium identities with prescribed body loads only.
None are used as optimal configurations.
"""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache


def arch(s):
    x, y = (1-s*s)/(1+s*s), 2*s/(1+s*s)
    assert x*x+y*y == 1 and x > Q(9, 10)
    return ((0, 0), (x, y), (2*x, 0), (0, 2*x), (2*x, 2*x))


def dot(x, y):
    return sum(u*v for u, v in zip(x, y))


def diff(x, y):
    return tuple(u-v for u, v in zip(x, y))


def add(x, y):
    return tuple(u+v for u, v in zip(x, y))


def mult(t, x):
    return tuple(t*u for u in x)


@lru_cache(None)
def center(t):
    X = arch(t)
    x, y = X[1]
    # Wall forces on each station. Body force makes the sum exact.
    f = ((-7+5*x, -4+5*y), (-3*x, -7*y), (6-2*x, -2+2*y),
         (-2, 2), (1, 3))
    assert sum(p[0] for p in f) == -2
    assert sum(p[1] for p in f) == -1
    return X, f


def check(t, u, v, a, b, p, sig):
    X, f = center(t)
    Z = [mult(Q(1, 2), add(A, B)) for A, B in zip(arch(u), arch(v))]
    if sig:
        Z[0], Z[1] = Z[1], Z[0]
    V = [diff(A, B) for A, B in zip(Z, X)]
    g = Q(1, 4)
    # Full left-to-right flow has size 2x, p varies the fraction removed.
    q = 2*X[1][0]*p
    L = Z[4][0]
    delta = 2*(X[4][0]-L)/g**2
    B = 6+1+2+3
    U = -sum(dot(fi, wi) for fi, wi in zip(f, V))
    P, A, signed = Q(0), Q(0), Q(0)
    for i, load, theta in ((0, 5, a), (1, 2, b)):
        d = diff(X[i+1], X[i])
        vdiff = diff(V[i+1], V[i])
        residual = (load*d[0]-q, (1-theta)*load*d[1])
        assert residual[0] >= 0
        P -= theta*load*d[1]*vdiff[1]
        signed += dot(residual, vdiff)
        A += max(0, dot(residual, vdiff))
    # Only the first station may have moved off its walls.
    wall = (7-q)*Z[0][0]+4*Z[0][1]
    assert wall >= 0
    assert 2*(P+U-signed-wall)/g == g*(B-q)*delta
    assert 2*(P+U-A-wall)/g <= g*(B-q)*delta
    # When a contact is preserved, its projected part can still turn on.
    if not sig and t < u and u == v and b == 0 and p == 1:
        d, w = diff(X[2], X[1]), diff(V[2], V[1])
        assert dot(d, w) < 0 and dot((0, 2*d[1]), w) > 0


def inverse_checks():
    # Nonnegative step density of the inverse, zero masses are skipped scores.
    number = 0
    for density in product((0, 1, 3), repeat=8):
        e = [0]
        for i in density:
            e.append(e[-1]+i)
        strongest = [0]*8
        for i in range(8):
            for j in range(1, 1+min(i, 8-i)):
                x = e[i+j]-2*e[i]+e[i-j]
                if x > 0:
                    strongest[i] = max(strongest[i], Q(x, 2*j))
        # Discrete right maximal estimate includes equality at lattice levels.
        for t in set(strongest)-{0}:
            assert 2*t*sum(w >= t for w in strongest) <= e[-1]
        number += 1
    for i in range(1, 101):
        # Geometric summation of Fourier multiplier bounds above and below 1.
        w = Q(i, 100)
        while w <= Q(1, 2):
            w *= 2
        assert (w*w/4+1/(w*w))*Q(4, 3) <= 6
    return number


if __name__ == "__main__":
    states = (Q(1, 20), Q(1, 10), Q(1, 5))
    frac = (Q(0), Q(1, 3), Q(1))
    count = 0
    for data in product(states, states, states, frac, frac, frac, (False, True)):
        check(*data)
        count += 1
    print("equilibrium data", count, "inverse sequences", inverse_checks())
