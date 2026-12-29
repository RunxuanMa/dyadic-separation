"""Exact sector, projection, and stopping checks for GapDescent."""
from fractions import Fraction as Q
from itertools import product


def sectors():
    # Coordinates (x,sqrt(3)*y). Two rational parameters for the unit circle.
    def contact(i):
        r = Q(1, 3) + Q(i, 10000)
        return (1 - 3*r*r)/(1 + 3*r*r), 2*r/(1+3*r*r)
    count = 0
    for i,j in product(range(-35,36),repeat=2):
        x,y = contact(i)
        w,z = contact(j)
        assert x*x+3*y*y == w*w+3*z*z == 1
        # The trial vector is (-1,-x/(sqrt(3)*y)).
        assert x > 0 and y > 0 and w > 0 and z > 0
        assert x-y*x/y == 0
        if -w+z*x/y>0:
            assert (Q(1,2)-x)+(w-Q(1,2)) < 0
        count += 1
    print("two contacts",count)


def projections():
    first = second = 0
    for h, b, c, d, y in product(range(-5, 6), repeat=5):
        # Set v_P=0. B lies one row below P, half a step left.
        vL, vB = -h,y
        if vL-vB + b + d < 0:
            continue
        if vB == -b:
            assert h <= 2*b + d
            first += 1
        # When C is active with P its height is c.
        assert c-vB >= h+c-b-d
        second += 1
    print("lower projections",first,second)


def shifts():
    tested = 0
    for row in product(range(-2,3),repeat=5):
        for du in range(-4,5):
            k = [max(a-du,b+du) for a,b in zip(row,row[1:]+row[:1])]
            assert sum((x-y)**2 for x,y in zip(row,row[1:]+row[:1])) <= (
                8*(sum(k)-sum(row)))
            tested += 1
    print("stationary layers",tested)


if __name__ == "__main__":
    sectors()
    projections()
    shifts()
