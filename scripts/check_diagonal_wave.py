"""Exact checks for DiagonalWave.md and the nullity formula in TightRows.md.

Run python3 -I scripts/check_diagonal_wave.py. No floating point or third-party
packages. 'Unexcluded' refers to this wave criterion, not to optimality.
"""
from fractions import Fraction as F
from math import gcd, isqrt

EXPECTED = {
    1: [(2, -1, 1), (3, 0, 1), (11, -1, 2), (11, 1, 2),
        (23, -2, 3), (23, 2, 3), (26, -1, 3), (26, 1, 3),
        (39, -3, 4), (47, 1, 4), (59, -4, 5), (66, -3, 5),
        (71, 2, 5), (74, 1, 5), (83, -5, 6), (107, 1, 6),
        (111, -6, 7), (122, -5, 7), (143, -7, 8), (143, 2, 7),
        (146, 1, 7), (179, -8, 9), (191, 1, 8), (194, -7, 9),
        (219, -9, 10), (242, 1, 9), (263, -10, 11)],
    2: [(8, -1, 1), (12, 0, 1), (44, -1, 2), (44, 1, 2),
        (92, -2, 3), (104, 1, 3), (156, -3, 4)],
}


def positive(u, v):
    """Strict sign of u + v*sqrt(3), with integral u,v."""
    if v == 0:
        return u > 0
    if v > 0:
        return u >= 0 or 3*v*v > u*u
    return u > 0 and u*u > 3*v*v


def excludes(g, d, a, b):
    # N*z = t + b*sqrt(3), 0 < z < 1/g. All floors are exact.
    N = g*d
    t = -b*a-d*((isqrt(3*b*b)-b*a)//d)
    assert positive(t, b) and positive(d-t, -b)
    j = (4*t+isqrt(48*b*b)+N)//(2*N)  # nearest integer to 2z
    c = 2*t-j*N
    assert positive(N-2*c, -4*b) and positive(N+2*c, 4*b)
    # gamma = |c+2b*sqrt(3)|/(2N). Multiply the margin by 4N^2/D:
    # (c+2b*sqrt(3))^2 - 16b*sqrt(3)*(t+b*sqrt(3)).
    u, v = c*c-36*b*b, 4*b*(c-4*t)
    assert (u, v) != (0, 0)
    return positive(u, v)


def tails():
    # For y >= 129, g*z_1 = 1-r/y+eps, with eps*y^2 < 1.4.
    # The reduced r/y cannot equal a half integer. Hence the distance
    # lambda to (g/2)Z is >= .48/y. Failure at b=1 implies lambda<2/y.
    # Then 16*lambda<1/4, so the distance scales exactly by 16.
    assert positive(-12, 7)  # 1/(sqrt(3)-1) < 7/5
    assert F(1, 2)-F(7, 5*129) > F(48, 100)
    assert positive(8, -4) and F(16*2, 129) < F(1, 4)
    assert positive(32*48**2, -4*100**2)
    # For the survivors, gamma^2 <= z/4 implies b < D/(16 sqrt(3) g).
    assert max(D for rows in EXPECTED.values() for D, _, _ in rows) == 263
    assert positive(-263, 160)


def finite_wave(g, x, y, l, r, b, steps):
    """A fully rational amplitude witness after 'steps' Pell iterations."""
    a, d = x*l+3*y*r, 3*y*y-x*x
    for _ in range(steps):
        x, y, l, r = 2*x+3*y, x+2*y, 2*l-3*r, 2*r-l
    assert 3*y*y-x*x == d and x*l+3*y*r == a and l*y+r*x == 1
    M, k = g*x, g*y
    assert gcd(M, k) == g and k >= 5 and k*k < 3*M*M and M*M < 3*k*k
    L = b*l % x
    R = (b-L*y)//x
    assert L*k+R*M == g*b and 0 < L*g < M
    z, delta = F(L, M), F(g*b, 2*M*k)
    tau = z-delta
    gamma = abs(2*tau-round(2*tau))/2
    assert 0 < delta < gamma <= F(1, 4)
    v2 = F(k*k, M*M+k*k)
    h2 = 1-v2
    lower = 8*v2*h2*delta/(gamma-delta)**2
    # v(2v-1) >= v^2-1/4, since (v-1/2)^2 >= 0.
    upper = min(F(1, 16), (v2-F(1, 4))/z)
    A = (lower+upper)/2
    assert 0 < A < F(1, 16)
    assert 2*v2-A*z > 0 and (2*v2-A*z)**2 > v2
    assert A*(gamma-delta)**2 > 8*v2*h2*delta, (g, x, y, b, steps)


def sieve():
    tails()
    steps = 8
    for g in (1, 2):
        survivors, waves = [], []
        for y in range(1, 129):
            for x in range(-y, y):
                if gcd(x, y) != 1:
                    continue
                r = pow(x, -1, y) if y > 1 else 0
                l = (1-r*x)//y
                assert l*y+r*x == 1
                d, a = 3*y*y-x*x, x*l+3*y*r
                for b in range(1, 257):
                    if excludes(g, d, a, b):
                        finite_wave(g, x, y, l, r, b, steps)
                        waves.append(b)
                        break
                else:
                    survivors.append((g*g*d, x, y))
        assert len(waves)+len(survivors) == 10044
        assert sorted(survivors) == EXPECTED[g]
        print(f"g={g}: {len(waves)} exclusions, max first b={max(waves)}, "
              f"all finite amplitude tests passed after {steps} Pell steps.")
        print(f"{len(survivors)} unexcluded (D,x,y):", sorted(survivors))


def nullity(M, k, p):
    """Exact sparse integer elimination on the contact and wall equations."""
    sites = [(i, j) for i in range(M+1) for j in range(k+1) if (i+j)%2 == p]
    indices = {site: 2*r for r, site in enumerate(sites)}
    pivots = {}

    def add(row):
        while row:
            t = min(row)
            if t not in pivots:
                pivots[t] = row
                return
            basis = pivots[t]
            a, b = row[t], basis[t]
            row = {j: b*row.get(j, 0)-a*basis.get(j, 0)
                   for j in row.keys() | basis.keys()}
            divisor = gcd(*row.values()) or 1
            row = {j: value//divisor for j, value in row.items() if value}

    # Scale the two velocity components by v,h to get integer coefficients.
    for (i, j), s in indices.items():
        if i in (0, M):
            add({s: 1})
        if j in (0, k):
            add({s+1: 1})
        for sign in (-1, 1):
            if (i+1, j+sign) in indices:
                t = indices[i+1, j+sign]
                add({s: -1, s+1: -sign, t: 1, t+1: sign})
    return 2*len(sites)-len(pivots)


def dimensions():
    cases = 0
    for k in range(5, 14):
        for M in range(1, 2*k):
            if k*k >= 3*M*M or M*M >= 3*k*k:
                continue
            for p in (0, 1):
                assert nullity(M, k, p) == (gcd(M, k)-1+p)//2
                cases += 1
    print(f"{cases} exact rank tests passed for TightRows.md (5 <= k <= 13).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    sieve()
    dimensions()
