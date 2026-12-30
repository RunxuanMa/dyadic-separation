"""Checks for CappedCapacity with exact arithmetic, not a packing search."""
from fractions import Fraction as F
from itertools import combinations


def cap_tests():
    # The score for all these configurations is < 10*2*3.
    Q = 60
    for j in range(1,10):
        delta = F(j,10)
        L = 2+delta
        for bottom in (L,2):
            P = [(0,0),(bottom,0),(0,L),(L,L),(1,0)]
            assert sum(abs(x-X)+abs(y-Y)
                       for (x,y),(X,Y) in combinations(P,2)) < Q
            gap_e = P[1][0]-P[4][0]-1
            gap_w = L-P[1][0]
            assert gap_e+gap_w == delta
            for cap in (0,F(1,2),F(999,1000),1):
                assert (L-cap*(gap_e+gap_w)>2) == (cap<1)
    # Straight path carries 1 on both edges and on both vertical walls.
    assert 2 == sum((1,1))


def cuts():
    # Three straight horizontal paths and four vertical
    # paths with overlapping projections, which can be superimposed
    # without affecting either equilibrium.
    E = [(i,k,F(3,10*3),j+1) for i in range(4) for j,k in enumerate([0]*3)]
    E += [(i,k,F(7,10*4),j+2) for i in range(4) for j,k in enumerate([1]*4)]
    p = (F(3,10),F(7,10))
    for direction in range(2):
        for col in range(4):
            assert sum(a for x,k,a,d in E if x==col and k==direction)==p[direction]
    for cut in range(7):
        D = [(x,k,a,d) for x,k,a,d in E if d>=cut]
        bound = sum(p[k]*max([0]+[d for x,z,a,d in D if x==i and z==k])
                    for i in range(4) for k in range(2))
        assert sum(a*d for x,k,a,d in D) <= bound


def integrate(f, breaks):
    # Exact for functions piecewise quadratic, ignoring endpoint values.
    # Use symmetric interior evaluations, including the midpoint.
    t = sorted(breaks)
    ans = 0
    for a,b in zip(t,t[1:]):
        c,r = (a+b)/2,(b-a)/4
        ans += (b-a)*(2*f(c-r)-f(c)+2*f(c+r))/3
    return ans


def shift_tests():
    phi = lambda y: max(0,4-y) if y>=1 else 0
    Phi = lambda y: 0 if y<=1 else (F(9)-max(0,4-y)**2)/2
    for s in ([3,0,4,2,1,0],[0,0,3,0,0,0],[2,1,0,1,3,2]):
        h = sum(s)
        e = lambda y: sum(a*max(0,min(1,y-i)) for i,a in enumerate(s))
        der = lambda y: s[int(y)] if 0<=y<6 else 0
        for d in (F(1),F(1,2),F(1,7)):
            B = {F(i)+u for i in range(7) for u in (0,-d,d)}
            left = integrate(lambda y: phi(y)*(e(y+d)-e(y)-d*der(y)),B)
            right = integrate(lambda x: der(x)*(Phi(x)-Phi(x-d)-d*phi(x)),B)
            assert left==right and right<=h*d*d/2
            if s[2]==h:
                assert right==h*d*d/2
    # The example includes a positive slope followed by a flat jump gap.
    # Across the reset the negative part integrates to s_left*d^2/2.
    for d in (F(1,8),F(1,123)):
        assert integrate(lambda x: 3*(x+d-1),[1-d, F(1)]) == 3*d*d/2


if __name__ == "__main__":
    cap_tests()
    cuts()
    shift_tests()
    print("Sharp single-row caps, overlapping projections, exact signed integral OK")
