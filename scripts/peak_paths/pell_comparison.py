"""Exact regression for PellComparison. No continuous optimization or floats.

Check the two coordinates, real finite steps from the CRT, signs with
signed shifts and reflections, and the infinite subfamily's arithmetic.
The proof for arbitrary centers and the global score comparison are analytic.
"""

from math import gcd, isqrt
from two_limits import Q, d, s

assert __debug__
lam = 2+s


def seeds():
    for h in range(8, 801, 4):
        # The interval for b is strictly open, with irrational endpoints.
        for b in range(isqrt(3*(h+2)**2)-5, isqrt(3*(h+1)**2)-2):
            assert 3*(h+1)**2 > (b+3)**2 and 3*(h+2)**2 < (b+6)**2
            if gcd(b, h) == 1:
                yield b, h


def thin():
    x, y = 4, 3
    last = 0
    for m in range(101):
        if m % 9 == 0:
            assert (x % 17, y % 17) == (4, 3)
        b, h = x-3, y-1
        assert 3*y*y-x*x == 11 and (x % 17, y % 17) != (3, 1)
        assert h % 4 == (0 if m % 2 else 2)
        if m % 2:
            assert h > 4 and b > h and gcd(b, h) == 1
            assert 3*(h+1)**2 > (b+3)**2 and 3*(h+2)**2 < (b+6)**2
            assert 3*h*h-b*b > last
            last = 3*h*h-b*b
            yield b, h
        x, y = 7*x+12*y, 4*x+7*y


def check(b, h):
    D = 3*h*h-b*b
    p = -pow(b-h, -1, h) % h
    a, r = divmod(b-D*p, h)
    assert not r
    c, r = divmod(a*a-3, D)
    assert not r and (2-a)*(2+a)+D*c == 1
    z = (s-a)/D
    assert z*h-p == Q(1)/(b+s*h)
    assert 0 < z < 1
    # The two lattice generators suffice for the two linear identities.
    for w, n in [(1, 0), (0, 1)]:
        u, m = (2-a)*w-D*n, c*w+(2+a)*n
        assert u == d*w+D*(z*w-n)
        assert z*u-m == lam*(z*w-n)
    M, k = b, h
    grids = differences = signs = 0
    for j in range(1, 16):
        M, k = 2*M+3*k, M+2*k
        if j not in (3, 8, 13, 15):
            continue
        grids += 1
        N = 2*M*k
        T = 2*k*pow(k, -1, M)-1
        assert T*T % N == 1
        assert D*T+a*N == M*M+3*k*k
        assert (M*M+3*k*k)**2-3*N*N == D*D
        # In particular 0 < T/N-z < D/N^2.
        for w in (-isqrt(k), -3, -1, 0, 1, 5, isqrt(k)):
            near = (T*w+N//2)//N
            for n in range(near-1, near+2):
                u, m = (2-a)*w-D*n, c*w+(2+a)*n
                v, v3 = T*w-N*n, T*u-N*m
                assert abs(v)*2 <= 3*N
                # Bound N * |v3-lambda*v| by D*(|u|+4|w|).
                # Test in the quadratic field by squaring the two one-sided
                # inequalities via Q.__lt__.
                bound = D*(abs(u)+4*abs(w))
                err = N*(v3-lam*v)
                assert -bound <= err <= bound
                differences += 1
                # Synthetic mark comparisons in index units. Include both
                # signs and center shifts in the end of the gap.
                for e1, e2 in ((1, 0), (2, 0), (1, -1), (-1, -1)):
                    inc, inc3 = e1*v+e2*w, e1*v3+e2*u
                    for side in (-1, 1):
                        g1 = side*max(k, 101*abs(inc), 100*D)
                        g2, g3 = g1+inc, g1+inc3
                        lo, hi = sorted((abs(g1), abs(g2)))
                        assert g1*g2 > 0 and 100*hi <= 101*lo
                        assert g1*g3 > 0 and 10*abs(g3) >= 9*lo
                        signs += 1
    return grids, differences, signs


if __name__ == "__main__":
    family = set(thin())
    cases = sorted(family.union(seeds()))
    counts = tuple(map(sum, zip(*(check(*pair) for pair in cases))))
    print(len(family), "shifted seeds,", len(cases), "distinct seeds")
    print(*counts, "grids, lifted differences, signed comparisons")
