"""Exact checks of the load and curvature fractions, independent of any solver.

The mechanical check uses the successive square-root polytope from paper II.
It recovers leading contact forces by testing each moving site in its
one-dimensional face direction. Only the leading term of the terminal
score gradient is needed, and it cancels in the ratios.
"""
from collections import defaultdict
from fractions import Fraction as F


def power_certificate(k):
    beta = F(1, 2**k)
    total_curvature = 0
    by_power = defaultdict(F)
    for j in range(k):
        p = beta * 2**j
        M = F(1, 2**(1+j))
        by_power[0] += M
        by_power[p] -= 2*M
        by_power[2*p] += M
        curvature = 2*p*p*M / (beta*(1-beta))
        assert curvature == p/(1-beta)
        total_curvature += curvature
    assert total_curvature == 1
    assert {p: a for p, a in by_power.items() if a} == {
        0: 1-beta, beta: -1, 1: beta}


def successive_faces(k):
    # Unit-domain displacements have leading powers h^p * 2^a.
    # h denotes the physical shrinkage from unit width, so t-1 ~ h.
    # Adjacent u vectors are orthogonal in the Gram matrix of paper II.
    def gram(i, j):
        if i == j:
            return 1
        if abs(i-j) == 2:
            return F(-1, 2)
        return 0

    p, a = F(1), F(0)
    lengths = []
    for i in range(1, k+1):
        assert gram(i, i+1 if i < k else i-1) == 0
        p, a = p/2, (a+1)/2
        lengths.append((p, a))
    beta, score_power = lengths[-1]
    # Multipliers in units of terminal gradient: the last one times
    # the last displacement tends to 1, each preceding product has
    # the leading term of the next multiplier. Smooth score forces on
    # the earlier sites are lower order since these loads diverge.
    h_exp, two_exp = F(0), F(0)
    quadratics, curvatures = [], []
    for p, a in lengths[::-1]:
        h_exp -= p
        two_exp -= a
        assert h_exp < 0 and h_exp+2*p == beta
        log2_ratio = two_exp+2*a-1-score_power
        assert log2_ratio.denominator == 1
        fraction = F(2)**int(log2_ratio)
        quadratics.append(fraction)
        curvatures.append(fraction*(2*p*p)/(beta*(1-beta)))
    assert quadratics == [F(1, 2**i) for i in range(1, k+1)]
    assert curvatures == [F(2**i, 2**k-1) for i in range(k)]
    assert two_exp+2*lengths[0][1]-score_power == 1-k
    assert sum(quadratics) == 1-beta


def patch():
    # Three bars meeting at (0,g). Stereographic parameters keep
    # a=sqrt(1-g^2) exact and all weights rational.
    for j in range(3, 103):
        t = F(1, j)
        g, a = 2*t/(1+t*t), (1-t*t)/(1+t*t)
        assert a*a+g*g == 1
        assert 2*g/g-2 == 0
        H = 2*(1-a)*a/g
        W = 2*g-H
        assert W-H == 2*(1-a)**2/g
        assert W == 2*(1-a)/g
        assert 0 <= W-H <= 2*g**3


if __name__ == "__main__":
    for depth in range(1, 65):
        power_certificate(depth)
        if depth > 1:
            successive_faces(depth)
    patch()
    print("64 dyadic identities, 63 successive face models, 100 three-bar tests passed")
