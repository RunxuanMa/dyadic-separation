"""Combinatorial and projection checks for the two comparison arms."""
from fractions import Fraction as Q
from itertools import product

def slots():
    cases = 0
    for k in range(1,12):
        for dx,dy in product(range(-k,k+1),repeat=2):
            if (dx+dy) % 2: continue
            for sig in [-1,1]:
                r = 4*k
                n = (20+sig)*r
                labels, turns = set(), set()
                for l in range(r,2*r):
                    z = (dx+2*l,dy)
                    # Solve by actually finding the two-line intersection.
                    q0 = z[0]-sig*z[1]
                    b = q0//2
                    turn = (n+b, sig*(n-b))
                    assert (turn[0]-z[0]) == sig*(turn[1]-z[1]) > 0
                    assert 0 < b == l + (dx-sig*dy)//2 <= 3*r
                    assert q0 <= 8*r
                    assert turn[0]-b == n and turn[1]+sig*b == sig*n
                    assert q0 not in labels and turn[1] not in turns
                    labels.add(q0)
                    turns.add(turn[1])
                    # Sum of the two telescoped projections. Test on
                    # independent coordinate vectors at the three sites.
                    for idx in range(6):
                        u,v,t,w,a,h = [int(z==idx) for z in range(6)]
                        first = t+sig*w-u-sig*v
                        second = -a+sig*h+t-sig*w
                        assert first+second == (a+sig*h)-(u+sig*v)+2*(t-a)
                    cases+=1
    print("comparison routes",cases)

def checks():
    count = 0
    for du,dv,dz in product(range(-6,7),repeat=3):
        # Physical step (1/2 + sqrt(3)g du, sign*(sqrt(3)/2+g dv)).
        # Take sqrt(3)g rational and work with y/sqrt(3).
        sg = Q(1,100)
        h = Q(1,2)+sg*dv/3
        x = Q(1,2)+sg*du
        p = 1+sg*(du+dv)/2
        a = x*x+3*h*h
        assert p*p<=a
        if a>=1:
            assert sg*(du+dv)+sg**2*(du*du+Q(dv*dv,3))>=0
        actual = sg*abs(dz)
        assert (-x-actual)**2>= (x-actual)**2
        count+=1
    print("projection tests",count)

if __name__=="__main__":
    slots()
    checks()
