"""Exact local tests and complete 480-site distance sums for ExposedSeam.md."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from runpy import run_path

D = 10**12
N = 480
SIDE = 48
PR = 10**9


def ceil_sqrt(q):
    """Ceiling of D sqrt(q), checked both ways."""
    v = isqrt((q.numerator * D**2 - 1) // q.denominator) + 1
    assert (v - 1)**2 * q.denominator < q.numerator * D**2 <= v**2 * q.denominator
    return v


def constants():
    d = F(12, 25)
    h2 = 1 - d*d
    z = F(1115, 100000)
    # h > sqrt(3)/2 + z, without rounding either radical.
    assert h2 - F(3, 4) - z*z > 0
    assert (h2 - F(3, 4) - z*z)**2 > 3*z*z
    assert F(98, 100)**2 + (F(188, 1000)+F(111, 10000))**2 > 1
    assert 17 * F(111, 10000) - F(188, 1000) == F(7, 10000)
    assert 2-2*d > F(101, 100)**2
    # Numerical inequalities used in DefectExchange.md, sections 3 and 6.
    x = F(51, 100)
    assert 1-x*x/2+x**4/24 < F(101, 100)*F(173205, 100000)/2
    x *= 2
    sin_lo = x-x**3/6+x**5/120-x**7/5040
    assert (F(314159, 300000)*sin_lo/x-F(173206, 200000))/6 > F(1, 1000)
    f2 = 1 - F(52, 100)**2
    assert f2 > F(854, 1000)**2
    assert h2 < F(878, 1000)**2 and h2 > F(85, 100)**2
    assert F(878+867-999, 1000) < F(85, 100)
    assert F(867, 1000)**2 > F(3, 4)
    assert F(999, 1000)**2 < 1 - F(2, 100)**2
    assert F(999, 1000)**2+F(24, 1000)**2 < 1


def make_points():
    # Centered 48 by 48 square, in integer coordinates with denominator D.
    h = ceil_sqrt(1-F(12, 25)**2)
    a = ceil_sqrt(F(3, 4))
    old, moved, changed = [], [], set()
    for side in (1, -1):
        for row in range(5):
            dx = 0 if not row else D*(48 if row % 2 else -2)//100
            for i in range(48):
                x = (2*i-47)*(D//2) + dx
                y = side * (19*D + (h+(row-1)*a if row else 0))
                old.append((x,y))
                if side == 1 and row == 0 and 5 <= i <= 22:
                    j = i-5
                    changed.add(len(old)-1)
                    if j:
                        x -= D//50
                        y += (1110 if j%2 else 1115)*(D//100000)
                    else:
                        y -= 188*(D//1000)
                moved.append((x,y))
    assert len(old) == len(moved) == N and len(changed) == 18
    return old, moved, changed


def score(points, changed):
    # The score in the unit square lies in [lo,hi], in units 1/PR.
    assert all(2*max(abs(x),abs(y)) <= SIDE*D for x,y in points)
    lo = hi = 0
    contacts = 0
    for j,(x,y) in enumerate(points):
        for i in range(j):
            u,v = points[i]
            q = (x-u)**2 + (y-v)**2
            assert q >= D**2
            if i in changed or j in changed:
                assert q > D**2
            contacts += int(q == D**2)
            a = isqrt(q * PR**2) // (SIDE * D)
            assert (a*SIDE*D)**2 <= q*PR**2 < ((a+1)*SIDE*D)**2
            lo += a
            hi += a+1
    assert contacts > 0
    return lo, hi


def example():
    old, moved, changed = make_points()
    a,b = score(old, set())
    c,d = score(moved, changed)
    scale = F(100000001, 100000000)
    assert all(2*max(abs(x),abs(y))*scale <= SIDE*D for x,y in moved)
    assert c > b
    print(f"{N} sites, {N*(N-1)//2} pairs per configuration.")
    print("Original score bounds /", PR, a, b)
    print("Moved score bounds /", PR, c, d)
    print("Move alone, lower bound /", PR, c-b)
    print("After dilation, lower bound /", PR, int(c*scale)-b)


def arithmetic():
    # Finite consistency tests of area, parity, effective count and the
    # unusually accurate irrational phase in ResidualModes.md, eq. (9).
    starts = run_path(str(Path(__file__).with_name("check_residual_rows.py")))["survivors"]
    count = 0
    for g, diff, x, y in starts:
        d = 3*y*y-x*x
        r = pow(x, -1, y) if y > 1 else 0
        l = (1-r*x)//y
        a = x*l+3*y*r
        for _ in range(25):
            x,y,l,r = 2*x+3*y, x+2*y, 2*l-3*r, 2*r-l
            M,k = g*x,g*y
            assert 3*k*k-M*M == diff == g*g*d
            assert l*y+r*x == 1 and x*l+3*y*r == a
            if k < 10:
                continue
            U = F(4*M*M*k*k, M*M+k*k)
            assert 0 < U*U-3*M*M*k*k
            assert (U-F(diff, 4)-F(diff**2, k*k))**2 <= 3*M*M*k*k
            assert (U-F(diff, 4)+F(diff**2, k*k))**2 >= 3*M*M*k*k
            # Rational parts of the phase identity, sqrt(3) terms cancel.
            assert F(l,M) == F(3*k, M*g*d)-F(a, g*d)
            assert F(3*k, M*g*d)-F(g, 2*M*k) == F(3*k*k+M*M, 2*g*d*M*k)
            for p in (0,1):
                corners = sum((i+j)%2 == p for i in (0,M) for j in (0,k))
                def parity(m, b):
                    return (m+2-b)//2
                n = sum(parity(M,b)*parity(k,b^p) for b in (0,1))
                u = sum(parity(k,p^(i%2)) for i in (0,M))
                u += sum(parity(M,p^(j%2)) for j in (0,k))
                assert 4*n-2*u+corners == 2*M*k
                count += 1
    print(count, "checkerboard parity, count, area and phase tests passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    constants()
    arithmetic()
    example()
