"""Exact two-load checks for WallMemory.md on a moving local arch."""
from itertools import combinations
from sympy import Matrix, Rational as Q, sqrt, expand, radsimp, simplify


def clean(x):
    return expand(radsimp(expand(x)))


def geom(a):
    L = 2*(1-a*a)/(1+a*a)
    H = 2*a/(1+a*a)
    assert (L/2)**2+H**2 == 1
    return L, [Matrix(z) for z in ((0,0),(L,0),(0,L),(L,L),(L/2,H))]


def score_and_body(X):
    f = [Matrix([0, 0]) for _ in X]
    S = 0
    for i,j in combinations(range(5),2):
        u = X[j]-X[i]
        dist = sqrt(u.dot(u))
        assert dist >= 1
        f[j] += u/(25*dist)
        f[i] -= u/(25*dist)
        S += dist
    return S, f


def check(a, c):
    lx, X = geom(a)
    ly, Y = geom(c)
    S, f = score_and_body(X)
    Sy, _ = score_and_body(Y)
    D = (S-Sy)/10
    t = 2*(lx-ly)
    H = X[4][1]
    F = -f[4][1]
    p = F/(2*H)
    assert F > 0 and D > 0 and t > 0
    base = f[1][0]+f[3][0]+f[2][1]+f[3][1]
    B = base+p*lx/2
    for i in (0,1):
        fwall = f[i]-p*(X[4]-X[i])
        assert (-1)**(i+1)*fwall[0] > 0 and fwall[1]<0
    assert clean(f[4][1]+2*H*p)==0
    rho = 1/(Q(5,4)*B)
    P = Q(5,4)*base
    pi = p/B
    R = Q(25,4)*F**2/(2*pi)
    u = [y-x for x,y in zip(X,Y)]
    def sq(v):
        return v.dot(v)
    s2 = pi*sum(sq(u[i]-u[4]) for i in (0,1))
    # The larger resistance bound is used, so the projected part of A
    # can be omitted, but is checked here in the first inequality.
    hess = sum((sq(u[i]-u[j])-
                ((u[i]-u[j]).dot(X[i]-X[j]))**2/sq(X[i]-X[j]))
               for i,j in combinations(range(5),2))/(3*25*B)
    assert clean(t-rho*D-s2-hess)>=0
    assert clean(P*t+Q(5,2)*F*(u[4][1]-u[0][1])-D)>=0
    assert clean(R*(t-rho*D)-(D-P*t)**2)>=0
    assert clean(R*s2-(Q(5,2)*F*(u[4][1]-u[0][1]))**2)>=0
    # Re-evaluate (1) for a contact-free pair and an earlier interior
    # wall distance. Neither is zero. Check the physical wall sign.
    edge = (2,4)
    i,j = edge
    b = Q(-3,7)
    G = (sq(Y[j]-Y[i])-sq(X[j]-X[i]))/2 + b*((ly-Y[4][1])-(lx-X[4][1]))
    assert G != 0
    assert simplify(G-((X[j]-X[i]).dot(u[j]-u[i])+sq(u[j]-u[i])/2
                      -b*t/2-b*u[4][1])) == 0


if __name__ == "__main__":
    check(Q(1,24),Q(1,8))
    check(Q(1,30),Q(1,5))
    print("Exact two-load bounds, signed gaps, pressure and resistance OK")
