"""Algebraic checks of FirstUnit, GapSquares, BrokenPorts, SmallCuts.

No need for a floating point tolerance. Checks finite combinatorics and
power counting, not the input geometric estimates or a true jump.
"""
from fractions import Fraction as Q
from itertools import product


def exponents(z, u, lam, broken):
    # Each variable here is the exponent of m, dropping logarithms
    # and the arbitrary m^kappa disk factor.
    a = -z
    b = -z-u
    U = 1+b
    R = 1+2*a
    A = -1-4*a
    B = -2*a
    count = a-b
    sig = -2
    H = Q(-4,7)
    q = -1-6*a
    d = -2*a
    ta = (-1-b)/2
    assert -Q(1,8) <= b <= a <= 0 and 2*a <= b
    assert ta < 3*b
    assert U+A >= 0 and U > B and 2*B < R and A < 0
    assert sig+B <= 2*A
    assert 2*H < U+sig
    assert q < 0 and Q(2,3)*(1+q) < U
    assert 2*B+A < d
    T = max(B+A, q)
    # Direct costs, before multiplying by the local vertical flux.
    if broken:
        terms = [
            -Q(3,4)+d,
            d-U,
            Q(3,2)*B-1,
            2*B+2*A,
            count-Q(2,3)+Q(2,3)*A+Q(1,2),
            count+R+sig,
            max(count+A, 2*B-1),
        ]
        assert terms == [
            -Q(3,4)+2*z, -1+3*z+u, -1+3*z, -2+12*z,
            -Q(5,6)+8*z/3+u, -1-2*z+u, -1+4*z+u
        ]
        power = Q(1,2)
    else:
        terms = [T, count+A]
        assert 2*A < U+sig
        power = 1
    # Quadratic terms computed from the two tests, not from (11).
    horizontal = count+sig+R + power*(U+A)+T
    cut = count+sig+R + count+2*A-U+2
    assert horizontal == (-2+11*z/2+u/2 if broken else -2+7*z)
    assert cut == -2+7*z+3*u
    Z_body, Z_P = b+2*a, -4*b
    assert max(terms)+Z_body <= -Q(27,32)
    assert max(terms)+Z_P <= -Q(1,20)
    assert horizontal+Z_body <= -2+5*lam/2
    assert max(horizontal+Z_P,cut) <= -2+19*lam/2
    # Young's inequality, plus the inner aperture.
    mbody = -Q(1,2)-3*lam
    y = -Q(3,2)+11*lam/2
    assert -Q(27,32) <= mbody
    assert max(-1, cut, horizontal+Z_P, horizontal+Z_body-mbody) <= y
    assert -Q(1,2)+4*lam < 0
    assert -Q(1,2)+H < -1
    assert 1+2*H < -lam


def power_tests():
    # Polytope 0<=z<=lam with three affine sectors.
    for lam in [Q(3,32), Q(11,96)]:
        for z in [Q(0), Q(1,16)]:
            exponents(z,z/2,lam,False)
        for z in [Q(1,16), Q(3,32)]:
            exponents(z,Q(3,32)-z,lam,True)
        for z in [Q(3,32), lam]:
            exponents(z,Q(0),lam,True)
    assert Q(3,2)-3*Q(11,96) == Q(37,32)
    assert Q(1,2)+Q(11,2)*Q(11,96) == Q(217,192)
    for eta in [Q(0), Q(1,18)]:
        s = eta/40
        lam = Q(1,9)+s
        assert Q(3,32) <= lam <= Q(11,96)
        assert Q(3,2)-3*lam+s == Q(7,6)-2*s
        assert Q(1,2)+Q(11,2)*lam+s+Q(1,18)-eta <= Q(7,6)-2*s
        assert Q(1,6)-s > Q(1,10)


def shifted_lines():
    n = 0
    # Horizontal positions are measured in half-steps here.
    r = 2
    for h in [102*r, 120*r, 200*r]:
        for offset in range(-h, h+1, 2):
            h0 = 0
            h1 = offset
            if abs(offset) > h-8*r:
                change = 12*r if offset>0 else -12*r
                h0 += change
                h1 -= change
            row_counts = {}
            for dx, dy in product(range(-r,r+1), repeat=2):
                X, Y = h0+2*dx, h1+2*dy
                assert max(abs(X), abs(Y-offset)) <= 20*r
                assert abs(Y-X) <= h
                j = (h+Y-X)//2
                assert 0 <= j <= h and X+j == Y+(h-j)
                row_counts[j] = row_counts.get(j,0)+1
                n += 1
            assert max(row_counts.values()) <= 2*r+1
    return n


def bins():
    # One common random offset. Work in units alpha/100 to avoid radicals.
    # Exact lengths cut by boundaries for all endpoint pairs.
    n = 0
    for p, q in product(range(-75,76), repeat=2):
        bottom, top = sorted((p,q))
        parts = 0
        for j in range(-2,3):
            x = j*100+50
            parts += max(0,min(top,x+10)-max(bottom,x-10))
        exact = sum((p-r+50)//100 != (q-r+50)//100 for r in range(-10,10))
        # Treat ties consistently by using the half-integer midpoint of each bin.
        exact_mid = sum((2*p-2*r-1+100)//200 != (2*q-2*r-1+100)//200
                        for r in range(-10,10))
        assert exact_mid <= parts <= abs(q-p)
        assert exact_mid == parts or (top-bottom>=100 and exact_mid==20)
        assert exact <= 20
        if -30 <= p <= 30 and -30 <= q <= 30:
            assert exact_mid == 0
        n += 1
    return n


def heights():
    # Lower and upper chain with integer increments. Compute the three
    # families of contributions both directly and by telescoping paths.
    n = 0
    for h in (2,4,6,8):
        for data in product((-2,0,1),repeat=6):
            value = lambda j,k: data[(j*j+k+2*j)%len(data)]
            N = 12
            for shift in (-1,0,1):
                paths = set()
                for x in range(0,N+1,2):
                    if not 0 <= x+shift*h <= N:
                        continue
                    y = x
                    t = 0
                    for j in range(h):
                        nxt = y+shift if shift else y+(-1)**j*(1 if x<N else -1)
                        assert 0 <= nxt <= N
                        t += value(j+1,nxt)-value(j,y)
                        assert (j,y,nxt) not in paths
                        paths.add((j,y,nxt))
                        y = nxt
                    assert y == x+shift*h
                    assert t == value(h,y)-value(0,x)
                    n += 1
    return n


if __name__ == "__main__":
    power_tests()
    print("FirstUnit: all affine power comparisons passed.")
    print("Two-line shifts:", shifted_lines())
    print("Common-height partitions:", bins())
    print("Endpoint paths:", heights())
