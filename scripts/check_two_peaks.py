"""Rational limiting inequalities and numerical two-length tests for TwoPeaks.md."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext

assert __debug__
lo = F(173205080, 10**8)
hi = F(173205081, 10**8)
assert lo**2 < 3 < hi**2
z, Z = (9+lo)/39, (9+hi)/39
e, E = 4*z-1, 4*Z-1
L, U = 1-3*Z, 1-3*z
t, T0 = 39/(4*hi), 39/(4*lo)
assert t*(1-Z) > 1 and T0*U < 1
assert (t*(1-Z)-1)/Z > F(1119, 100)
assert t*(1/E-1)-4/e > F(1054, 100)
assert T0*(1/e-1)-4/E < F(1055, 100)
r = F(13, 2)
assert 4-r*E > 0 and r*L > 1
assert T0*(2+r*U)-r-t*(4-r*E)*(r*L-1)/4 < F(1052, 100)
assert 39*hi/128*F(2, 5)*r < F(14, 10)
assert 39*lo/128*F(31, 100)*4/E > F(64, 10)
assert L > E and t*(1-4*E) > 2
print("rational bounds passed")

# The rest is a numerical reproduction, separate from the proof.
getcontext().prec = 75


def solve(M,k):
    N = 2*M*k
    L = (3*k+9*M)//39
    R0 = (1-L*k)//M
    assert L*k+R0*M == 1 and L*M+3*R0*k == -9
    Z = 2*L*k
    T = Z-1
    assert T*T%N == 1 and T*Z%N == Z
    v = k/D(M*M+k*k).sqrt()
    h = M*v/k
    B = v*(2*v-1)
    a = 1/(2*v)
    c = D(Z)/N-D(1)/4
    d = D(T)/N-D(1)/4
    b, R = 1/(2*h), 1/c
    for it in range(10):
        u = 2*v-B*R*c/v
        x = v-B*R*(d+1/D(N))*a
        y = h+B*R*(d-1/D(N))*b
        f = x*a-y*b+B*R*(a*a+b*b)/8
        g = (x*x+y*y-u*u)/(2*B)
        xr,yr = -B*(d+1/D(N))*a, B*(d-1/D(N))*b
        yb = B*R*(d-1/D(N))
        fb = -yb*b-y+B*R*b/4
        fr = xr*a-yr*b+B*(a*a+b*b)/8
        gb = y*yb/B
        gr = (x*xr+y*yr)/B+u*c/v
        det = fb*gr-fr*gb
        b += (fr*g-gr*f)/det
        R += (gb*f-fb*g)/det
    for i in (0,1):
        for j in (0,1):
            dx = x+(i+j)*a*B*R/4
            dy = y+(i-j)*b*B*R/4
            gap = dx*dx+dy*dy-u*u
            if i:
                assert gap > B
            else:
                assert abs(gap) < D('1e-55')
    C = [N//8,3*N//8]
    C += [N-1-i for i in reversed(C)]
    gaps = [(C[(j+1)%4]-C[j])%N for j in range(4)]
    assert max(gaps)<T and min(gaps)*2>Z
    assert all(N-1-x in C for x in C)
    # Exhaust the two window counts and reflection rules in the first sample.
    if N < 10000:
        for m in range(N):
            assert T*m%N == ((m%(2*M))*L*k-(m%(2*k))*R0*M)%N
            for step in (T,Z):
                assert sum((q-m)%N < step for q in C) in (1,2)
    return (u-1)*N/B


M,k = 3,4
for j in range(1,8):
    M,k = 7*M+12*k, 4*M+7*k
    print(M,k,format(solve(M,k),'.11f'))
