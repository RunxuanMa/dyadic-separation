"""Exact checks for ObliqueDisks. No assumptions about absence of defects."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def exponents():
    for z in [Q(1, 6), Q(1, 4)]:
        R, A, B = 1-z, -1+2*z, z+Q(1, 200)
        Z, H, L = -2*z-Q(1, 6)+Q(1, 200), R-Q(15, 100), Q(38, 100)
        T = -1+3*z+Q(1, 200)
        N = 5*z/2+Q(15, 1000)
        assert N+Z <= -Q(21, 1000)
        assert B+H+L-2*R <= -Q(265, 1000)
        assert H > L > B and R > 2*B
        assert max(A+2*B+Z-R, 2*A+B-R) < -1-Q(1, 100)
        costs = [A+Z+(R-H), Z+T-Q(1, 10), Z+N-1, R+2*A-2*L]
        for rho in (L+2*A, Q(1, 10)+A-L):
            costs.append(Z+Q(26, 100)+rho)
            for v in (-z, T):
                costs.append(-Q(26, 100)+rho+Q(1, 10)+v)
        assert max(costs) < -1-Q(6, 1000)
        print(z, "largest exponent for (9)", max(costs))


def denominators():
    # g=1 after rescaling. Test the largest possible numerator, K itself.
    # Bound the integrals of the log differences by harmonic sums.
    count = 0
    harm = [Q(0)]
    for k in range(1, 8):
        harm.append(harm[-1] + Q(1, k+1))
    for K in combinations_with_replacement(range(7), 7):
        for shift in range(1, 4):
            total = Q(0)
            for a, b in zip(K, K[shift:]):
                diff = Q(a, 1+a) - Q(a, 1+b)
                assert 0 <= diff <= Q(b-a, 1+b) <= harm[b]-harm[a]
                total += diff
                for outside in range(a+1):
                    inside = a-outside
                    assert min(1, a) <= 2*Q(outside, 1+a)+2*min(1, inside)
            assert total <= shift*(harm[K[-1]]-harm[K[0]])
            count += 1
    print("monotone profiles with shifts", count)


if __name__ == "__main__":
    exponents()
    denominators()
