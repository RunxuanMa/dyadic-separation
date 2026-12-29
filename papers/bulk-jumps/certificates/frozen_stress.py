"""Independent exact tests of ReverseScore, FrozenStress and ReleaseLayers.

No numerical optimization. The five-site arch is a square global branch
by paper I. The higher order test is a reduced scalar chain, not a
claim of realization by optimal packings in a square.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random

from sympy import Matrix, Rational, expand, eye, ones, radsimp, sqrt


def norm2(matrix):
    return sum(x*x for x in matrix)


def exact(x):
    return expand(radsimp(expand(x)))


def reverse_score(n, rng):
    # Integer coordinates rescaled into the unit square.
    den = 47
    mat = lambda: Matrix(n, 2, lambda i, j: Rational(rng.randrange(den+1), den))
    X, Y = mat(), mat()
    H = eye(n)-ones(n)/n
    U, V = H*X, H*Y
    P = Matrix([[0, 1], [-1, 0]])
    dets = Matrix(n, n, lambda i, j: Matrix.vstack(
        X[i, :]-X[j, :], Y[i, :]-Y[j, :]).det())
    assert H*dets*H == -U*P*V.T-V*P.T*U.T
    M = U.T*U
    assert 0 < M.det() and M.trace() <= Rational(n, 2)
    A = M.inv()*U.T*V
    Z = V-U*A
    a = A.trace()/2
    K = P*A.T+A*P.T
    assert norm2(K) == 4*norm2(A-eye(2)*a)
    assert norm2(H*dets*H) == norm2(U*K*U.T)+2*norm2(U*P*Z.T)
    # The rational lower bound det(M)/trace(M) on lambda_min
    # suffices to evaluate the last inequality without radicals.
    kappa = M.det()/M.trace()/n
    assert norm2(dets) >= 4*kappa**2*n*norm2(V-a*U)


def arch():
    n = 5
    X = [Matrix([x, y]) for x, y in ((0, 0), (2, 0), (0, 2), (2, 2), (1, 0))]
    pairs = list(combinations(range(n), 2))

    def score(Y):
        return sum(sqrt(norm2(Y[i]-Y[j])) for i, j in pairs)/n**2

    f = [Matrix([0, 0]) for _ in X]
    for i, j in pairs:
        v = X[i]-X[j]
        force = v/(sqrt(norm2(v))*n**2)
        f[i] += force
        f[j] -= force

    # In physical coordinates direct expansion of the two distances
    # to the upper corners gives 4/(25 sqrt(5)) times sqrt(h).
    A = 4/(25*sqrt(5))
    assert (f[4]-Matrix([0, -A])).applyfunc(exact).is_zero_matrix
    r = Matrix([0, A/2])
    L1 = A/2
    # The right pattern omits the middle site's lower wall.
    # Direct equilibrium is impossible since its horizontal bars
    # cannot balance a nonzero vertical component.
    assert (f[4]+2*r).applyfunc(exact).is_zero_matrix
    loads0 = [v.copy() for v in f[:4]]
    loads1 = [Matrix([0, 0]) for i in range(4)]
    for i in (0, 1):
        loads0[i] -= r
        loads1[i] -= L1*(X[4]-X[i])
    assert ((X[4]-X[0])+(X[4]-X[1])).is_zero_matrix
    B0, B1 = 0, 0
    for i in range(4):
        for a in (0, 1):
            sign = X[i][a]-1
            assert sign*loads0[i][a] > 0 and sign*loads1[i][a] >= 0
            if sign == 1:
                B0 += loads0[i][a]
                B1 += loads1[i][a]
    cost = B1+2*norm2(r)/(2*L1)
    assert exact(cost-A) == 0 and exact(B1-A/2) == 0

    cases = 0
    for width in (Rational(8, 5), Rational(24, 13), Rational(198, 101)):
        h = 2-width
        archy = sqrt(1-width**2/4)
        assert archy**2 < h
        base = [Matrix([x, y]) for x, y in (
            (0, 0), (width, 0), (0, width), (width, width), (width/2, archy))]
        for pattern in range(4):
            Y = [v.copy() for v in base]
            if pattern & 1:
                Y[4][1] += h/20
            if pattern & 2:
                Y[2][0] += h/30
                Y[3][1] -= h/40
            assert min(norm2(Y[i]-Y[j]) for i, j in pairs) >= 1
            u = [y-x for x, y in zip(X, Y)]
            wall0, wall1 = 0, 0
            for i in range(4):
                for a in (0, 1):
                    gap = (width-Y[i][a]) if X[i][a] else Y[i][a]
                    assert gap >= 0
                    sign = X[i][a]-1
                    wall0 += gap*sign*loads0[i][a]
                    wall1 += gap*sign*loads1[i][a]
            gap1 = wall1+L1*sum((norm2(Y[4]-Y[i])-1)/2 for i in (0, 1))
            square = sum(L1*norm2(u[4]-u[i]-sqrt(h)*r/L1)/(2*sqrt(h))
                         for i in (0, 1))
            dv = score(X)-score(Y)
            rem = -dv-sum(a.dot(b) for a, b in zip(f, u))
            assert exact(dv+rem+square-sqrt(h)*cost-h*B0-wall0-gap1/sqrt(h)) == 0
            assert exact(rem) >= 0
            assert exact(gap1) >= 0 and exact(wall0) >= 0
            if pattern == 0:
                assert exact(gap1) == exact(wall0) == 0
                assert exact(dv) <= sqrt(h)*A+h*B0
            cases += 1
    return cases


def scalar_chain(k):
    # A reduced nested opening with u0=h and
    # u_i^2=2 u_(i-1)-u_(i-1)^2. Direct leading constants: 2^a_i.
    gamma = F(1, 2**k)
    a = [F(0)]
    for _ in range(k):
        a.append((1+a[-1])/2)
    # Minimize x_1 + sum x_(i+1)^2/(2 x_i), x_(k+1)=1.
    # The KKT equations first give x_2^2=2 x_1^2, then
    # (x_(i+1)/x_i)^2=2 x_i/x_(i-1). Work in base-two exponents.
    ratio = [None, F(1, 2)]
    for i in range(2, k+1):
        ratio.append((1+ratio[-1])/2)
    x = [None]+[F(0)]*(k+1)
    for i in range(k, 0, -1):
        x[i] = x[i+1]-ratio[i]
    cost = F(1)
    for i in range(1, k+1):
        e = 2*x[i+1]-1-x[i]-x[1]
        assert e.denominator == 1
        cost += F(2)**int(e)
        assert ratio[i] == a[i]
        # Scale at which each centered square in (5) is tight.
        j = k-i
        s, t = (2**j-1)*gamma, (2**(j+1)-1)*gamma
        assert t-s == F(1, 2**i) and t-2*s == gamma
    assert cost == 2**k and x[1]+k == a[-1] == 1-gamma


if __name__ == "__main__":
    rng = Random(7866503)
    for i in range(32):
        reverse_score(4+i % 9, rng)
    cnt = arch()
    for k in range(1, 65):
        scalar_chain(k)
    print(f"32 exact scatter checks, {cnt} square arch checks and 64 scalar chains passed")
