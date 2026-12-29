"""Finite checks of SlidingPorts (5) and the powers in ShellPressure.
Run with python3. No geometric or equilibrium assertions are tested here.
"""
from fractions import Fraction as F
from itertools import product


def differences(v):
    return [b-a for a, b in zip(v, v[1:])]


def square(v):
    return sum(x*x for x in v)


def windows():
    n = 0
    for v in product(range(-2, 3), repeat=7):
        d = differences(v)
        w = list(v)
        for width in range(1, 8):
            assert w == [max(v[i:i+width]) for i in range(8-width)]
            dw = differences(w)
            for i, delta in enumerate(dw):
                if delta > 0:
                    assert delta <= d[i+width-1]
                if delta < 0:
                    assert d[i] <= delta
            # Even the bound without the factor two holds by separating signs.
            assert square(dw) <= square(d)
            w = [max(x,y) for x,y in zip(w, w[1:])]
            n += 1
    return n


def check():
    # d=m^b, a=m^-z. All exponents below are affine, so vertices suffice.
    zeta = F(1,1000)
    eta = zeta/4
    for b in [F(0), F(1,40)]:
        for z in [F(0), F(1,12)-b/4]:
            A = b - 1 + 4*z
            B = b + eta + 2*z
            U = 1-z
            R = 1-2*z
            H = F(-4,7)+b/7
            W = (b-1)/2
            T = A+B
            assert 1+2*H < -z
            assert (b-1+z)/2 < -3*z
            assert A < 0 and B < U
            assert 2*A < U-2
            # sigma B <= C A^2 uses eta=zeta/4 and z>=zeta, separately.
            assert (-2+B-2*A)-eta <= 0
            assert H+b/2 < W and W+H < -1
            assert b-1 < W-3*z
            assert W+b+4*z < 0
            assert T+b+4*z < 0
            # Coefficients under the two square roots.
            C = -2+R+U+A+T
            D = -2+R+2*A-U+2
            assert C == eta+3*b-2+7*z
            assert D == 2*b-2+7*z
            assert max(C+b+4*z, D) < 2*b-1
            assert max(T-4, (C-4)/2) < -1
            assert T-eta-3*z <= W-3*z
            assert (C-3*z-eta)/2 == F(3,2)*b-1+2*z
            assert 4*b-1+16*zeta < 0
    # m, d, Y, M exponents after setting a=(d^2 Y/(m M))^(1/10).
    a = [F(e,10) for e in [-1,2,1,-1]]
    first = [F(-1,2), F(1,2), 0, 1]
    second = [-1, F(3,2), F(1,2), F(1,2)]
    target = [F(-4,5), F(11,10), F(3,10), F(7,10)]
    assert [x+3*y for x,y in zip(first,a)] == target
    assert [x-2*y for x,y in zip(second,a)] == target


if __name__ == "__main__":
    check()
    print("Shell pressure exponents OK.")
    print("Sliding maxima, number of sequence-width pairs:", windows())
