"""Rational checks for ConeRepair (4), (6)--(11). No finite-size claim."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product


def exponents():
    for gamma in (Q(1,10), Q(12,100), Q(165,1000), Q(1,6)-Q(1,10**6)):
        gap = Q(1,6)-gamma
        p = gamma+gap/2
        q0, q1 = Q(1,2)+gap/4, Q(1,2)+gap
        assert gamma < p < Q(22,100)
        assert Q(1,2) < q0 < q1 and q1+p < 1-2*gamma
    assert 54 < 55 < 61 and 13+61 < 100-2*12
    assert 3*Q(131,100)*10**5 < 5*10**5
    # Weighted counting, on any geometric subdivision.
    data = [2**i for i in range(12)] + [8]*512 + [11]*7
    assert sum(2**j*sum(x>2**j for x in data) for j in range(11)) <= sum(data)


def gaps():
    checks = 0
    for d in range(40, 254, 2):
        m = d+1
        for start, z in product([0, 2, m-1, m+1, 2*m-2, 2*m], [0, -2, 2]):
            if not 0 <= start+z <= 2*m:
                continue
            sign = 1 if start <= m else -1
            u = (d+z*sign)//2
            v = d-u
            counts = [Counter() for _ in range(3)]
            for A in range((d+4)//5, d//4+1):
                for B in range((d+9)//10, 3*d//20+1):
                    t, x = 0, start
                    for j, w in enumerate([A,B,u-A,v-B]):
                        assert w > 0
                        x += sign*(-1)**j*w
                        t += w
                        assert 0 <= x <= 2*m and (x-t)%2 == 0
                        if j < 3:
                            counts[j][t] += 1
                    assert t == d and x == start+z
                    checks += 1
            for c in counts:
                assert max(c.values())*d <= 40*sum(c.values())
    print("gap paths:", checks)


def rays():
    checks = 0
    for m in range(2, 27):
        for d in range(1,m):
            for x in range(2*m+1):
                for a in range(d+1):
                    end = x+2*a-d
                    if not 0 <= end <= 2*m:
                        continue
                    turn = x+a if x<=m else x-(d-a)
                    assert 0 <= turn <= 2*m
                    assert abs(turn-x)+abs(turn-end) == d
                    checks += 1
    print("two-leg paths:", checks)


def horizontal():
    checks = 0
    for k, h, err in product(range(-15,16), [101,997,100003], range(-18,19)):
        t = Q(k,1000)
        y = 2*t/(1+t*t)
        H = 2*t*t/(1+t*t)
        assert (1-H)**2+y*y == 1
        lam = Q(1,h)
        b, c = 1-lam, 1-2*lam
        delta = Q(err,1000)
        yp = b*y+lam*delta
        # h(y)-y^2/2=h(y)^2/2. This upper charge suffices, including y=0.
        charge = 3*lam*H*H+2*lam*abs(y*delta)
        assert 1-c*H+charge>0
        assert (1-c*H+charge)**2+yp*yp>=1
        checks += 1
    print("signed mixed steps:", checks)
    # Critical long rows with equal tiny differences. Maximal adverse sign
    # can erase a whole row if the envelope tolerance is too large.
    for h in (101, 500, 10001):
        lam=Q(1,h)
        for l in (100, 101, 1001):
            m = l*l
            y = Q(1,l)
            a = y/100
            c = 1-2*lam
            mixed = m*((1-lam)*y-2*lam*a)**2
            # b^2 >= c alone does not suffice with the envelope error.
            # Positive correction is essential. Check its size and the
            # actual target factor (1-3*lambda) separately.
            assert mixed < c and c-mixed < lam/20
            assert mixed > 1-3*lam > 0


if __name__ == "__main__":
    exponents()
    rays()
    gaps()
    horizontal()
