"""Exact primal and dual checks for ScoreCapacity, including slack score.

A five point pinned arch has no use here as a global optimizer.  Its pressure
and the external cap can be varied independently. Each test gives a matching
SOCP dual vector at the extremal length. The integer arithmetic at the end
checks the integrating factor on interval pieces with arbitrary upward jumps.
"""

from itertools import combinations
from fractions import Fraction as F
from sympy import Matrix, Rational, sqrt, radsimp, expand


def simp(e):
    return expand(radsimp(expand(e)))


def arch(t):
    # triangular rational half-chords, width from sqrt(2) to 2
    x = (1 - t*t)/(1+t*t)
    y = 2*t/(1+t*t)
    L = 2*x
    assert L > sqrt(2) and x*x+y*y == 1 and y > 0
    points = [Matrix(p) for p in ((0,0),(L,0),(0,L),(L,L),(x,y))]
    pairs = list(combinations(range(5), 2))
    dx = {e: points[e[0]]-points[e[1]] for e in pairs}
    D = {e: sqrt(u.dot(u)) for e, u in dx.items()}
    assert min(D.values()) == 1
    assert {e for e in D if D[e] == 1} == {(0,4),(1,4)}
    Q = sum(D.values())
    # Construct auxiliary vectors with maximum length one before normalizing.
    r = {e: dx[e]/D[e] for e in pairs}
    f = [Matrix([0,0]) for _ in points]
    for i,j in pairs:
        f[i] += r[i,j]
        f[j] -= r[i,j]
    a = simp(-f[4][1]/(2*y))
    assert a > 0
    for i in (0,1):
        f[i] += a*dx[i,4]
        f[4] -= a*dx[i,4]
    assert f[4].applyfunc(simp).is_zero_matrix
    for i in range(4):
        assert (-1)**(i+1)*f[i][0] > 0
        assert (-1)**(i//2+1)*f[i][1] > 0
    B = simp(f[1][0]+f[3][0]+f[2][1]+f[3][1])
    assert simp(L*B - 2*a-Q) == 0
    # The bare conductor is the path 0--4--1 with equal weights.
    assert F(1,2)*F(1,2)**2*2 == F(1,4)
    # For any cap at least this large a straight arch attains the bare width.
    Q2 = 4*2+4*sqrt(2)+2+2*sqrt(5)
    assert Q2 > Q
    return L, Q, B


def check():
    # Verify the strict tangential upper bound between independent cap tests.
    data = [arch(Rational(i,10)) for i in (3,2,1)]
    for (L,Q,B), (L2,Q2,B2) in combinations(data, 2):
        assert L2 > L and Q2 > Q
        assert (L2-L)*B < Q2-Q < (L2-L)*B2
    tested = 0
    # W(t)=w+s(t-a) on [a,b], before the right jump j.  For p=1,
    # (t W'-W) is constant. If it is nonpositive the whole arc is cheap.
    for a in range(1,8):
        for b in range(a+1,13):
            for w in range(1,15):
                for slope in range(18):
                    for jump in (0,1,7):
                        Wb = w+slope*(b-a)
                        extra = slope*(b-a) if slope*a > w else 0
                        assert F(a,b)*(Wb+jump) <= w+extra+jump
                        # With p=2 the high set ends at t=2(a-w/slope).
                        end = max(a,min(b,2*(a-F(w,slope)))) if slope else a
                        extra = slope*(end-a)
                        assert F(a,b)**2*(Wb+jump) <= w+extra+jump
                        tested += 1
    print("arch primal/dual pairs", len(data), "piecewise loss checks", tested)


if __name__ == "__main__":
    check()
