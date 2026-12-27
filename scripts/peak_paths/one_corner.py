"""Integer replay for OneCorner.md. The sample radii certify feasibility only."""
from fractions import Fraction as F
from math import gcd, isqrt
from frontier import sign, quotient
from levels import parameters

assert __debug__
seeds = {(2, 3), (-1, 3), (3, 4), (-1, 4)}
primary, secondary = set(), set()
for y in range(1, 51):
    for x in range(1-y, y+1):
        if gcd(x, y) != 1:
            continue
        D, a = parameters(x, y)
        q = quotient(D, 0, -a, 1)
        assert sign(D+q*a, -q) > 0 and sign(D+(q+1)*a, -q-1) < 0
        if sign(D+q*a, -q-4) > 0:
            continue
        if sign(D+a, -5) > 0:
            primary.add((x, y))
        elif sign(D+a, -3) > 0:
            secondary.add((x, y))
assert primary == seeds
assert secondary == {(1, 2), (-2, 3)}
print("First endpoint classification", sorted(primary), sorted(secondary))


def grid(M, k):
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    assert (T*T-1) % N == (T*Z-Z) % N == 0
    z0, z1 = F(Z, N), F(Z-2, N)
    assert z0 > z1 > 0

    def equation(R):
        # R=k*t. The two coordinates are R/2+dx, C+G*sqrt(3).
        dx = (F(k, M)-R/2)/z0
        C = 1/z1
        G = R/2*(1-C)
        return sign((R/2+dx)**2+C*C+3*G*G-R*R, 2*C*G)

    # At 2/s the equation has positive sign. Check the upper endpoint.
    low0 = F(2*k, M)
    assert sign(2, -low0) < 0 and equation(low0) < 0
    # Uniform bounds on shifts for the whole bracket (2/s,2k/M).
    assert sign(F(k, M), -F(1, 3)-z0/30) < 0  # dx < R/20
    assert sign(-1-z1*low0/20, low0/2) < 0  # dy < R/20
    assert low0 < F(5, 4)
    den = 10**45
    l = isqrt(4*den*den//3)+1
    h = 2*k*den//M
    assert equation(F(l, den)) > 0 and equation(F(h, den)) < 0
    while h-l > 1:
        m = (l+h)//2
        val = equation(F(m, den))
        assert val
        if val > 0:
            l = m
        else:
            h = m
    assert equation(F(l, den)) > 0 > equation(F(h, den))

    # F(m) in units of 1/(2N). Check the coordinates, including
    # all four reflected wall conditions, and both kinds of edges.
    def f(j):
        a = j % N
        return N-2*a if a else 0

    def x(j):
        return f(j+1)-f(j)+2

    def H(j):
        return f(j+T)-f(j)+2*T

    counts = [0, 0, 0]
    for i in range(N):
        if i % M == 0:
            assert f(i)+f(T*i) == 0
        if i % k == 0:
            assert f(i)-f(T*i) == 0
        # Positive diagonal components R/2+(x+H)*dx, sR/2+(x-H)*dy
        # with x, H divided by 2N. Negative diagonal follows by reflection.
        u, v = x(i), H(T*i)
        case = [(0, 0), (0, 2*N), (N, N)].index((u, v))
        counts[case] += 1
        assert (case == 2) == (i == 0 or i == N-1)
        assert f(i+Z)-f(i)+2*Z >= 0
    assert counts == [N-T-1, T-1, 2]
    print("M,k,n:", M, k, (M+1)*(k+1)//2,
          "diagonal counts:", counts, "floor(10^45*k*t):", l)


for M, k in sorted(seeds):
    for _ in range(3):
        M, k = 2*M+3*k, M+2*k
        if k >= 30:
            grid(M, k)
