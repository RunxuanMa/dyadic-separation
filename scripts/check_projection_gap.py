"""Rational checks for the projection, velocity and radial-motion notes.

Run python3 -I scripts/check_surface_exchange.py first for the input intervals.
The integration below is a lower sum with analytic error terms.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).with_name("check_surface_exchange.py")))
root = previous["root"]
atan_reciprocal = previous["atan_reciprocal"]
check = previous["check"]


def lower_integral(n, beta):
    """Bound J_beta in ProjectionGap §3.1, using integers until division."""
    assert n > 0 and 1 <= beta <= F(11, 10)
    num, den = beta.numerator, beta.denominator
    d = 4*n*den  # common denominator of x and z at cell midpoints
    scale = 10**12

    def primitive(z):
        """Return 2 d^2 G(z/d) for the even periodic primitive."""
        z = abs((z+d//2) % d-d//2)
        return z*z if z <= d//4 else d*d//8-(d//2-z)**2

    def norm(a, b):
        return isqrt(scale**2*(a*a+b*b))//(2*n)

    def mixed(i, j):
        return (norm(n+i, n-j)-norm(n-i, n-j)
                -norm(n+i, n+j)+norm(n-i, n+j))

    prev = [mixed(0, j) for j in range(n+1)]
    total = 0
    for i in range(n):
        row = [mixed(i+1, j) for j in range(n+1)]
        x = (2*i+1)*den
        for j in range(n):
            z = (2*n-2*j-1)*num
            p = primitive(x+z)-primitive(x-z)  # P in units 1/(4 d^2)
            lo = max(0, prev[j]-2)
            hi = row[j+1]+2
            assert hi >= lo
            # The errors h^2 and h, with h=1/(2n), in the same units as P.
            total += lo*(p-16*den*den)-(hi-lo)*(max(-p, 0)+8*d*den)
        prev = row
    return F(total, n*n*scale*4*d*d)


def projection():
    # Endpoints of certified intervals in check_surface_exchange.py.
    p_lo, p_hi = F(".277615149865"), F(".277615149866")
    q_hi, gap = F(".134286850134"), F(".211060639273")
    g3 = F(".134052498638")
    h3 = (3/(2*root(root(3)/2))).hi
    for beta, windows in [
        (F(1), [(17, ".00552259"), (1990, "17.904")]),
        (F("1.03322"), [(100000, ".116")]),
    ]:
        assert ((1+root(2))/2).hi**2 < 1+1/beta**2
        val = lower_integral(256, beta)
        assert val > F(".00205")
        print(f"beta={beta}, lower sum for J exceeds {int(val*10**10)}/10^10")
        k = F(".0041")**2/(1+1/beta**2)
        linear = p_lo-(1+beta**2)*q_hi
        for window, target in windows:
            ell = window-h3
            rhs = min(linear*ell, linear*window)-g3+k*ell**2/(p_hi*ell+gap)
            assert rhs > F(target)
            print(f"length {window}, certified main term > {target}")


def velocity():
    assert (1/root(2)+F(1, 4)).hi**2+F(1, 16) < 1
    assert (15/(65536*root(2))).lo > F(".00016")
    assert F(15, 64)+F(5, 256) < F(".254")
    for beta, margin, tail in [
        (F("1.03315"), ".001201", ".001"),
        (F(1), "18.0028", "15.97"),
    ]:
        k = 1+beta**2
        delta = F(".27761514")-k*F(".13428686")+F(".00016")/k
        if beta > 1:
            assert delta > F(".0000680222")
        rhs = delta*(1990-F("1.612"))-F(".134053")
        assert rhs > F(margin) and rhs/(1+F(".254")/k) > F(tail)
    print("Velocity inequalities and two truncated integral margins passed.")


def radial():
    pi = 16*atan_reciprocal(5)-4*atan_reciprocal(239)
    a = root(root(3)/2)
    gamma = 34-16/a-2*a
    c2 = gamma/(2*root(2*pi))
    check("radial displacement", c2, "2.98123010", "2.98123011")
    check("path rotation", gamma/(4*root(2)), "2.64204639", "2.64204640")
    check("sqrt curvature", c2/root(24*root(2)), ".51171998", ".51171999")
    assert (gamma/(34*root(2))).lo > F(".30")


def angular_growth():
    # Use inverse exponents so the endpoint q=infinity is exact.
    for inv_q in [F(0), F(1, 1000), F(1, 20), F(1, 8), F(1, 7), F(99, 595)]:
        gamma = 1/(F(1, 2)+inv_q)
        s = 2*gamma
        assert 3 < s <= 4
        assert (2*gamma-2)/gamma+2*inv_q == 1
        assert F(1, 2)+(gamma-1)/gamma+inv_q == 1
        assert 2+s*(1-2*inv_q) == 2*s-2
        assert gamma*(1-2*inv_q) == s-2
        assert 2-3*gamma/s == F(1, 2)
        theta = (1-3/s)/(4*(2-2/s))
        assert theta == (1-6*inv_q)/(8*(3-2*inv_q)) > 0
        if inv_q == 0:
            assert theta == F(1, 24)
        if inv_q == F(1, 8):
            assert theta == F(1, 88)
    print("Angular growth exponent identities passed at six inverse exponents.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    projection()
    velocity()
    radial()
    angular_growth()
