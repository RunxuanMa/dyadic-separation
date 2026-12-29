"""Exact checks on grids for ForceArea, including collinear overlap.

Auxiliary tension in direction v is represented by a formal coefficient
w[|v|^2] times v.  The area identity is checked *before* specializing
w[r] to 1/(n^2 sqrt(r)).  Squares here supply equilibria, not a claim
about global optimality or a limit of optimizers.
"""
from itertools import combinations, product
from functools import cmp_to_key
from sympy import Rational, symbols, sqrt, expand


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def det(x, y):
    return x[0]*y[1] - x[1]*y[0]


def dot(x, y):
    return x[0]*y[0] + x[1]*y[1]


def order(edge1, edge2):
    u, v = edge1[0], edge2[0]
    def half(w):
        return int(w[1] < 0 or (w[1] == 0 and w[0] < 0))
    return half(u)-half(v) or -det(u, v)


def check(size):
    vertices = list(product(range(size+1), repeat=2))
    n = len(vertices)
    ends = {a: [] for a in vertices}
    real = {a: [] for a in vertices}
    wires = []
    w = {r: symbols(f"w{r}") for r in range(1, 2*size**2+1)}
    for p, q in combinations(vertices, 2):
        v = sub(q, p)
        c = w[dot(v, v)]
        ends[p].append((v, c))
        ends[q].append((sub(p, q), c))
        wires.append((p, q, v, c))
    active = []
    pressure = [0, 0]
    for axis in (0, 1):
        for k in range(size+1):
            coeff = 5 + (k + 2*axis) % 4
            for j in range(size+1):
                p = (j, k) if axis == 0 else (k, j)
                v = (1, 0) if axis == 0 else (0, 1)
                real[p].append(((-v[0], -v[1]), coeff))
                coeff -= sum(t*u[axis] for u, t in ends[p])
                real[p].append((v, coeff))
                if j < size:
                    q = (p[0]+v[0], p[1]+v[1])
                    active.append((p, q, v, coeff))
                else:
                    pressure[axis] += coeff
    expected = pressure[0]*pressure[1]
    at_sites = crossing = through = J = 0
    count_cross = count_pass = 0
    for p in vertices:
        rays = sorted(ends[p]+real[p], key=cmp_to_key(order))
        sx = sy = area2 = 0
        for v, t in rays:
            area2 += det((sx, sy), v) * t
            sx += v[0]*t
            sy += v[1]*t
        assert expand(sx) == expand(sy) == 0
        at_sites += area2 / 2
        J += sum(t*s for (a, t), (b, s) in combinations(real[p], 2)
                 if det(a, b))
        for a, b, v, t in wires:
            if det(v, sub(p, a)) == 0 and dot(sub(p, a), sub(p, b)) < 0:
                through += Rational(1, 2)*t*sum(abs(det(v, r))*u for r, u in rays)
                count_pass += 1
    for (a, b, v, t), (p, q, u, s) in combinations(wires+active, 2):
        if (det(v, sub(p, a))*det(v, sub(q, a)) < 0
                and det(u, sub(a, p))*det(u, sub(b, p)) < 0):
            crossing += abs(det(v, u)) * t * s
            count_cross += 1
    assert expand(at_sites+crossing+through-expected) == 0
    # Evaluate easy bounds with certified rational intervals.
    scale = 10**14
    def enclose(poly):
        from math import isqrt
        lo = hi = 0
        for term in expand(poly).as_ordered_terms():
            coeff, rest = term.as_coeff_Mul()
            assert coeff.is_Rational
            r, d = 1, 0
            for symbol, power in rest.as_powers_dict().items():
                if symbol == 1:
                    continue
                r *= int(symbol.name[1:]) ** int(power)
                d += int(power)
            lower = isqrt(scale**2 // r)
            u = Rational(lower, scale*n**(2*d))
            v = Rational(lower+1, scale*n**(2*d))
            lo += min(coeff*u, coeff*v)
            hi += max(coeff*u, coeff*v)
        return lo, hi
    assert enclose(crossing + through)[0] >= 0
    assert enclose(sum(pressure)/2 - crossing - through)[0] > 0
    assert enclose(60*at_sites-J)[0] > 0
    print("sites", n, "proper intersections", count_cross, "passes", count_pass)


if __name__ == "__main__":
    for side in (1, 2, 3, 4):
        check(side)
