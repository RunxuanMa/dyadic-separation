"""Finite checks for TangentPaths. Constants in geometric estimates
and hypotheses about optimizers are outside these checks."""
from fractions import Fraction as F
from itertools import product


def powers():
    for z in (F(1,6), F(1,4)):
        R = 1-z
        A = -1+2*z
        B = F(1,200)+z
        Z = max(-F(1,6)+F(1,200)-2*z, -2+3*z)
        h = -1+z/2-F(1,100)
        n = max(B, B+A-h, -1+3*z-h)
        assert h > -1 and n == F(5,2)*z+F(3,200)
        assert max(n, 2*B)+Z <= -F(1,50)
        assert F(1,4)+B+Z <= -F(1,20)
        assert R+2*A <= -F(1,4)
        assert R+Z-(F(17,20)-3*z) <= -F(1,100)
        assert 2*h+R == -1-F(1,50)
        assert B+F(1,3) < R
    assert F(1,4)+F(1,200)+F(1,3) == F(353,600)


def mask_steps(n):
    count = 0
    for steps in product([(1,-1), (1,0), (0,-1)], repeat=n):
        x = y = 0
        q, p = {}, {}
        for u, v in steps:
            if u == 1 and v == -1:
                for col in (x,x+u):
                    q[col] = q.get(col,0)+1
                for col in (y,y+v):
                    p[col] = p.get(col,0)+1
            x += u
            y += v
        assert max([0]+list(q.values())+list(p.values())) <= 2
        count += 1
    return count


def bin_checks():
    # alpha is rescaled to 1, offset spans [-1/8, 1/8], grid step 1/64.
    count = 0
    for x, y in product(range(-80,81), repeat=2):
        crossings = sum((2*x-2*t-1+64)//128 != (2*y-2*t-1+64)//128
                        for t in range(-8,8))
        assert crossings <= 3*abs(x-y)
        if x == y:
            assert crossings == 0
        count += 1
    return count


def integer_steps():
    count = 0
    # Rational unit contacts with distinct gaps to the next integer.
    for row in product(range(-4,5), repeat=5):
        u = [F(x,40) for x in row]
        a = [(1-x*x)/(1+x*x) for x in u]
        b = [2*x/(1+x*x) for x in u]
        short = len(a)-sum(a)
        work = sum(x*x for x in b)
        assert short <= work <= 2*short and work < F(1,4)
        for n in (len(a)-1, len(a), len(a)+1):
            if abs(sum(a)-n) <= F(1,4):
                assert len(a) == n and work <= 2*abs(sum(a)-n)
        count += 1
    return count


if __name__ == "__main__":
    powers()
    print("Powers OK")
    print("Directed words:", mask_steps(10))
    print("Shifted bins:", bin_checks())
    print("Rational chains:", integer_steps())
