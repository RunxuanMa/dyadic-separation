"""PowerPressure and ExteriorMesh. Rational scale and disjoint-layer checks only."""
from fractions import Fraction as Q
from itertools import product, combinations

def endpoints():
    # m-exponents. The functions checked below are affine at fixed choices
    # of endpoints, including the upper/lower endpoints of log-free scales.
    for d,z in product((Q(0),Q(1,40)),(Q(0),Q(1,100))):
        for eta,a in product((Q(0),z/2),(-Q(1,18)+d/6,-z)):
            yield d,z,eta,a

for d,z,eta,a in endpoints():
    H = (d-4)/7
    W = (d-1)/2
    A = d-1-4*a
    B = d+eta-2*a
    r = -A
    rho = 2*a
    tau = (d-1-a)/2
    assert d < Q(1,2)+4*a
    assert B < r and r > 0
    assert r <= 1+rho-2*z  # strict when z>0
    assert B/2-1 <= A
    assert 1+rho+A <= B
    assert 1+2*H < a
    assert -rho <= 1+A and B-a <= 1+A < Q(2,5)
    assert tau < 3*a
    assert H+d/2 < W and H+W < -1
    assert H < W+a and d-1 < W+3*a
    # absorption in units X/m^2
    assert W+2*d-8*a <= -Q(1,18)+7*d/6 < 0
    assert 3+4*A <= -Q(1,9)+4*d/3 < 0
    assert B+A == 2*d-1+eta-6*a
    # simultaneous use of the localized horizontal loads
    assert 1-2*r+A == 1+3*A
    assert 1-2*r+2*A == 1+4*A

for d,w in product((Q(0),Q(1,40)),(Q(0),Q(1,5),Q(1),Q(5))):
    a=-Q(1,18)+d/6+w/9
    # Y/M=m^w
    assert 1+2*d-6*a+w == 2+(d-1)/2+3*a == Q(4,3)+d+w/3
    # t=1/(m-g^2 E/2), n dt/t ~ dE/m
    assert 1+2*d-1 == 2*d
    assert Q(4,3)+d-1 == Q(1,3)+d

# Adjacent pairs with arbitrarily many empty bins between endpoints.
checks=0
for size in range(2,13):
    for rows in combinations(range(12),size):
        pairs=list(zip(rows, rows[1:]))
        for start in range(12):
            for stop in range(start,12):
                crosses=sum((start<=i<=stop) != (start<=j<=stop)
                            for i,j in pairs)
                assert crosses<=2
                touched=sum(i<=stop and start<=j for i,j in pairs)
                assert touched<=2*(stop-start+1)
                checks+=1
print(f"PowerPressure: rational exponents and {checks} row/interval cases OK.")
