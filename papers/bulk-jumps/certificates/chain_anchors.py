"""Rational regression checks for ChainAnchors.md."""
from fractions import Fraction as F
from math import gcd
from itertools import product


def clips():
    # use rational unit steps with arbitrary signs
    tests = 0
    for t, c, y in product(range(-16,17), range(1,6), range(-19,20)):
        a,b = F(256-t*t,256+t*t), F(32*t,256+t*t)
        assert a*a + b*b == 1
        B = F(c,25)
        y0 = F(y,20)
        y1 = y0 + b

        def clamp(z):
            return max(-B,min(B,z))

        j = clamp(y1) - clamp(y0)
        assert abs(j) + abs(b-j) == abs(b)
        assert 1-(b-j)**2 >= (abs(a)+j*j/2)**2
        tests += 1
    print(tests, "perpendicular clips")


def interpolation():
    tests = 0
    for l in range(1,41):
        for R in (2,3,7,10,40):
            for u in (F(1,200000),F(1,7),F(1)):
                for S in (0, min(l,R), F(min(l,R),2)):
                    for D in (max(0,S-2*u),min(l,S+2*u)):
                        mix = 2*u/(l-D+2*u)
                        assert mix*D/l+(1-mix)*(1+2*u/l) == 1
                        assert mix**2*(2*l*(l-S)) <= 16*R*u
                        tests += 1
    print(tests, "path interpolation tests")


def norm(z):
    x,y = z
    return x*x+x*y+y*y


def product_check():
    for a,b,c,d in product(range(-7,8), repeat=4):
        assert norm((a,b))*norm((c,d)) == norm((a*c-b*d,a*d+b*c+b*d))
    print("triangular basis multiplication OK")


def long_paths():
    for j in range(1,10001):
        r=10*j+1
        n=3*(r*r-1)//4
        p=(2*n-1-r)//2
        assert gcd(p,r)==1 and norm((p,r)) == n*n+1
        # D < n+1, so 1/(4*n+2) < h < 1/(4*n).
        assert F(n+2,4*n+2) > F(1,4)
        assert F(1,4*n)**2*(n*n+1) < F(3,4)
    print("10000 primitive long chains OK")


if __name__ == "__main__":
    clips()
    interpolation()
    product_check()
    long_paths()
