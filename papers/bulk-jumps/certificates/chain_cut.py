"""Exact checks of the chain cuts with sloping non-graph contacts and at the two tips."""
from fractions import Fraction as Q
from itertools import product


def unit(j):
    t = Q(j, 32)
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def norm2(x, y):
    return x*x+y*y


def slopes():
    tests = tails = 0
    # Entire chains with the two possible slopes, changing sign in any order.
    a, b = unit(4)
    assert 16*b*b < 1+Q(1,10)
    assert (2*(a*a-b*b)-1) > 0
    rays = sorted({(u*x,v*y) for u,v in product((-1,1),repeat=2)
                   for x,y in [unit(k) for k in range(33)]})
    # Even if the other unit point lands above the horizontal extension of the path.
    for signs in product((-1,1),repeat=3):
        path = [(i*a,b*sum(signs[:i])) for i in range(4)]
        for (i,(x,y)),(p,q) in product(enumerate(path), rays):
            X,Y = x+p,y+q
            assert norm2(p,q)==1
            if any(norm2(X-u,Y-v)<1 for u,v in path):
                continue
            if X<=0 or X>=3*a:
                h = path[0][1] if X<=0 else path[-1][1]
                tails += 1
            else:
                j = X//a
                h = path[j][1]+signs[j]*b*(X/a-j)
            assert q*(Y-h) >= 0
            if i not in (0,3):
                assert abs(q) >= abs(p)
                assert q*(Y-h) > 0
            tests += 1
    print("separated extra contacts, at horizontal tails", tests,tails)


def powers():
    # Bounds for trigonometric constants in ChainCut.
    assert 3 < Q(7,4)**2 and 5*(2+Q(7,4))+1 < 20 and 6*(2+Q(7,4))+1<24
    a, w = Q(1,10), Q(1,16)
    assert Q(37,32)-a+Q(1,320)==1+Q(19,320)<1+w
    z,Z = Q(1,32), Q(1,6)
    # Z(u) as two powers m^p for u=m^{-t}, dropping logs.
    for t in (z,Z):
        p,q = -a-2*t, -1+w+3*t
        assert max(p,q) < -t
        assert max(p+2*t,q+2*t) <= -a
        assert q+2*t <= -Q(5,48)
    assert 1-Z+2*p == -Q(1,30)
    assert 1-Z+2*q == -Q(1,24)
    assert 2*z-a == -Q(3,80)
    print("tip exponents",1-Z+2*p,1-Z+2*q,2*z-a)


if __name__ == "__main__":
    slopes()
    powers()
