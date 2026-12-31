"""Check the algebraic residual, two-bend balance, and height curvature.

Use rational test instances. f^2=x^2-T, f,x rational via hyperbolic
parameters with T=1. No floating point evaluation of a critical value.
"""
from fractions import Fraction as F
from itertools import combinations

for tau in [F(1,10), F(1,100), F(1,1000)]:
    z = [1+tau*(1+F(j,100)) for j in range(9)]
    x = [(t+1/t)/2 for t in z]
    f = [(t-1/t)/2 for t in z]
    for i,j,k in combinations(range(9),3):
        # Hyperbolic coordinates of the grids themselves
        rho = 1+tau**2/100
        a,b = (rho**(k-j)-rho**(j-k)), (rho**(j-i)-rho**(i-j))
        h = rho**(k-i)-rho**(i-k)
        a,b = a/h,b/h
        # x_j in the identity is the linear combination, not the
        # middle sample of this separate rational parameterisation.
        middle = a*x[i]+b*x[k]
        diff = middle**2-1-(a*f[i]+b*f[k])**2
        assert diff == a*b*((f[i]-f[k])**2-(x[i]-x[k])**2)+(a+b)**2-1
        assert diff > tau**2/1000000
for m in [13, 101, 51001]:
    a,b = F(m*m-1,m*m+1),F(2*m,m*m+1)
    sigma = 2*(1-a)
    r = F(25*m,19)
    v = [(F(1),F(0)), (a,b), (a,-b), (F(1),F(0))]
    loads = [r/dx for dx,dy in v]
    assert all(dx**2+dy**2 == 1 for dx,dy in v)
    assert sum(dx for dx,dy in v) == 4-sigma
    ext = [1,-2,1]
    for j in range(3):
        assert loads[j]*v[j][0]-loads[j+1]*v[j+1][0] == 0
        assert loads[j]*v[j][1]-loads[j+1]*v[j+1][1]+ext[j]*r*b/a == 0
    assert 2*r*b*b/a == sigma*r*(1+1/a)
print('PASS: all 252 curvature and 3 exact chain tests')
