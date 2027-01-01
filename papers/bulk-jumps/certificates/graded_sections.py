"""Rational exponent and force-sign tests for GradedSections, TurningPorts.

No asymptotic search or graph optimality is inferred from these checks.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def powers():
    count = 0
    u = F(7, 36)
    w = 1-2*u
    U = 1-u
    for delta in (F(0), F(1, 1000)):
        nu = F(7, 12)+10*delta
        zeta = delta/100
        for near, r in ((True, u), (True, zeta), (False, zeta), (False, F(0))):
            B, A, Q = zeta+2*r, -1+4*r, -1+6*r
            Z = [-nu-3*r, -2+4*r, F(-4)] if near else [-nu, F(-2)]
            tests = [B-1+2*r, A, 4*r-F(9, 10), 5*r-1, B-1+r, 2*A+r]
            for j in Z:
                tests += [B+j, 6*r+j, 1-2*r+A+j,
                          1+B+A+j, 1+Q+j, F(1, 2)+F(3, 2)*B+j]
                if near and r == u:
                    tests += [j+F(7, 6), j+w, j+1]
            for exponent in tests:
                assert exponent <= -3*delta, (near, r, exponent)
                count += 1
        b = F(1, 20)
        width = F(11, 20)
        k0 = -1+4*b
        assert k0 == -F(4, 5)
        terms = [2*u-nu, b-u, w-nu-3*b, w-2+4*b, width-nu, width-1,
                 (1+k0)/2-width, 1-width+zeta+k0, 1-2*width,
                 2*(1-width)-F(95, 100), -1+4*u+(1-U)/2]
        for exponent in terms:
            assert exponent <= -2*delta
            count += 1
        # Work in each K bin divided by k. Logs are absorbed by slack.
        for k, j in product([F(-1), k0], [-nu-3*u, -2+4*u, -4]):
            for r in [0, F(1, 6)+(1+k)/3, w+k/2, (1+k)/2, F(1, 25)]:
                assert j+r-k <= -3*delta
                count += 1
    return count


def widths():
    count = 0
    for U, width, k in product([F(4, 5), F(5, 6)],
                               [F(1, 2), F(62, 100)], [F(-1), -F(4, 5)]):
        h = F(1, 5)
        assert width-h < F(1, 2)
        assert width < U
        assert U+2*k < k/2
        assert width+k < 0
        for t in [h+F(1, 2)-U, width+k, width+h+(k-U)/2]:
            assert t < F(1, 25)
            count += 1
        for t in [0, F(1, 6)+(1+k)/3, width+k/2, (1+k)/2, F(1, 25)]:
            assert t-k <= F(7, 6)
            count += 1
    return count


def reaction_sign():
    # Use the exact x force balance at each node, including broken rows.
    rng = Random(48512399)
    count = 0
    for width in range(1, 32):
        for j in range(200):
            baseline = [0, 1, 100000][j % 3]
            H = [baseline+rng.randint(0, 20) for _ in range(width+1)]
            if baseline == 0:
                H[rng.randrange(len(H))] = 0
            # Out-of-row, plus body, forces cancel H_left-H_right.
            other = [H[t+1]-H[t] for t in range(width)]
            total = sum(map(abs, other))
            U = [rng.randint(-300, 300)]
            for t in range(1, width):
                # True contact gives nonpositive projection increment.
                U.append(U[-1]-rng.randint(0 if H[t] else -300, 7))
            tau = min(H)
            side = H[0]*U[0]-H[-1]*U[-1]
            inside = sum(H[t]*(U[t]-U[t-1]) for t in range(1, width))
            assert side+inside+sum(r*u for r, u in zip(other, U)) == 0
            assert tau*(U[0]-U[-1]) >= 0
            assert side >= tau*(U[0]-U[-1])-total*(abs(U[0])+abs(U[-1]))
            count += 1
    return count


if __name__ == "__main__":
    print(powers(), "graded powers,", widths(), "local powers,",
          reaction_sign(), "horizontal sections checked")
    assert F(7, 12)-F(1, 9) == F(17, 36)
