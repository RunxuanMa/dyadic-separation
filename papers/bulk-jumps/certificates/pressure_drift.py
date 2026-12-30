"""Exact center jet and two different labelings of a later arch.

The local example verifies algebra and signs, not global optimality.
"""
from itertools import combinations
from sympy import Rational as Q, Matrix, sqrt, eye, ones, expand, radsimp
from wall_memory import geom, score_and_body

pairs = list(combinations(range(5), 2))


def tidy(x):
    return expand(radsimp(expand(x)))


def dot(A, B):
    return sum(a.dot(b) for a,b in zip(A,B))


def check():
    L,X = geom(Q(1,24))
    L2,Y0 = geom(Q(1,8))
    S, f = score_and_body(X)
    Sy,_ = score_and_body(Y0)
    dy = (S-Sy)/10
    t = 2*(L-L2)
    assert dy > 0 and t > 0
    h = X[4][1]
    # Use h, rather than E or z, for independent differentiation.
    Lh = -4*h/L
    Lhh = -(4+Lh**2)/L
    Xh = [z*Lh/L for z in X[:4]]+[Matrix([Lh/2,1])]
    Xhh = [z*Lhh/L for z in X[:4]]+[Matrix([Lhh/2,0])]
    def Hess(V):
        out = [Matrix([0,0]) for _ in X]
        for i,j in pairs:
            a,v = X[j]-X[i], V[j]-V[i]
            length = sqrt(a.dot(a))
            v = (v-a*(a.dot(v)/length**2))/(25*length)
            out[i] -= v
            out[j] += v
        return out
    fh = Hess(Xh)
    zh = tidy(-Q(5,2)*dot(f,Xh))
    zhh = tidy(-Q(5,2)*(dot(fh,Xh)+dot(f,Xhh)))
    assert zh>0
    s = tidy(-2*Lh/zh)
    T = tidy((-2*Lhh-s*zhh)/zh**2)
    assert T>0
    # Raw reactions at the two lower corners include contact loads.
    p = tidy(-f[4][1]/(2*h))
    ph = tidy(-(fh[4][1]+2*p)/(2*h))
    w,wh = list(f[:4]),list(fh[:4])
    for i in (0,1):
        w[i] += p*(X[i]-X[4])
        wh[i] += ph*(X[i]-X[4])+p*(Xh[i]-Xh[4])
    def total(W):
        return tidy(W[1][0]+W[3][0]+W[2][1]+W[3][1])
    B,Bh = total(w),total(wh)
    assert tidy(s*B-Q(4,5))==0
    assert tidy(T*B+s*Bh/zh)==0
    k = Q(5,4)*s
    kp = Q(5,4)*T
    pi = tidy(k*p)
    pi_dot = tidy(kp*p+k*ph/zh)
    assert pi>0
    signs = [(-1,-1),(1,-1),(-1,1),(1,1)]
    def E(V,W):
        return sum((V[i]-V[4]).dot(W[i]-W[4]) for i in (0,1))
    assert tidy(T*zh**2-2*(pi*E(Xh,Xh)+k*dot(fh,Xh)))==0
    for perm in ((0,1,2,3,4),(0,3,2,4,1),(2,3,0,1,4)):
        Y = [Y0[i] for i in perm]
        u = [y-x for x,y in zip(X,Y)]
        R = tidy(-Q(2,5)*dy-dot(f,u))
        slack = sum((Y[i]-Y[4]).dot(Y[i]-Y[4])-1 for i in (0,1))
        J,Jp = pi*slack,pi_dot*slack
        for i,sgn in enumerate(signs):
            for j,c in enumerate(sgn):
                gap = (L2 if c==1 else 0)-c*Y[i][j]
                assert gap>=0 and c*w[i][j]>0
                J += 2*c*k*w[i][j]*gap
                Jp += 2*c*(kp*w[i][j]+k*wh[i][j]/zh)*gap
        J,Jp = tidy(J),tidy(Jp)
        assert (J==0)==(perm==(0,1,2,3,4))
        if J!=0:
            assert J>0 and Jp!=0
        A = tidy(t+J-s*dy)
        assert tidy(A-pi*E(u,u)-2*k*R)==0
        cross = pi*E(Xh,u)+k*dot(fh,u)
        assert tidy(Jp-T*dy-pi_dot*E(u,u)-2*kp*R+2*cross/zh)==0
        # K=3 follows here even pairwise as |dY|<=3<=3|dX|.
        K = 3
        assert tidy(2*K*R-dot(Hess(u),u))>=0
        assert tidy(2*K*T*A*zh**2-4*cross**2)>=0
    print("Center jet, mixed variation, wall signs and three arch comparisons OK")


def centering():
    # Noncollinear, unequally spaced, anisotropic test.
    X = Matrix([[1,2],[3,8],[-2,1],[5,6],[8,1]])
    U = Matrix([[4,1],[2,-3],[15,7],[0,1],[-2,-12]])
    C = eye(5)-ones(5)/5
    A,V = C*X,C*U
    V -= A*(A.T*V).trace()/(A.T*A).trace()
    W = V*Matrix([[0,1],[-1,0]])
    assert A.T*W==W.T*A
    D = Matrix(5,5,lambda i,j:(X.row(i)-X.row(j)).dot(W.row(i)-W.row(j)))
    H = A*W.T+W*A.T
    assert C*D*C==-H
    assert (D**2).trace() >= (H**2).trace()
    assert (H**2).trace() == 2*((A.T*A)*(W.T*W)+(A.T*W)**2).trace()
    print("Double centering and squared cross term OK")


if __name__ == "__main__":
    centering()
    check()
