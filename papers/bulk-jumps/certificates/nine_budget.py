"""Exact rational checks of the algebra in NineBudget and LayerStress.
No lattice or optimizer existence is inferred from these scalar tests.
"""
from fractions import Fraction as Q
from itertools import product


def verify(m, G, E, f_score, pressure, size):
    # m,g independent here. N=8mg-4g² is verified without rounding.
    g = G / m
    n = m * m
    sig = E * g * g / 2
    ell, theta, a = m - sig, sig / g, 1 - sig / 2
    assert 0 < sig < Q(1, 10)
    c = n * g * g / (2 * ell)
    N = 8 * m * g - 4 * g * g
    k = Q(n, m * m) * N / (16 * E) * m / ell * (1 + 4 * g * g / N)
    assert k * E * g == c
    assert (m + 1)**2 / ell - ell == 2 * (1 + sig) + (1 + sig)**2 / ell

    r = (1 - theta) / (theta * (1 + 1 / a))
    work = r * 2 * (1 - a) / (g * a)
    h = r * 2 * (1 - a * a) / (g * a)
    assert work + theta * (1 + r) == 1
    assert (1 + a) * work == h == 1 - theta
    assert 0 <= work - theta * r <= theta * r * sig / (1 - sig)
    assert (r / (2 * a))**2 * (1 - a * a) < 1
    # General signed remainder, including a nonzero residual wall flow.
    rho = Q(m, 11)
    bx = r + rho
    signed = 1 - theta * (1 + bx) - work
    L = 1 + theta + theta * rho - (signed + work - theta * r)
    assert L == E * g * (1 + bx)
    by = (pressure + f_score) / (1 + bx)
    assert k * L * by - c * f_score == c * pressure
    atom_y = size / (c * (1 + bx))
    assert k * L * atom_y == size


def run():
    count = 0
    for args in product((100, 10000, 10**8),
                        (Q(1, 8), Q(1, 2), Q(6), Q(27)),
                        (Q(129130, 10**5), Q(12935, 10**4), Q(1296, 1000)),
                        (Q(0), Q(1, 5)), (Q(1), Q(10**20)), (Q(1, 7), Q(4, 5))):
        verify(*args)
        count += 1
    # (start, end) relative loss gaps, one extending past z.
    z = Q(3, 4)
    gaps = [(Q(0), Q(1, 10)), (Q(1, 4), Q(1, 3)), (Q(7, 10), Q(11, 10))]
    d = [min(b, z) - a for a, b in gaps]
    area = sum((min(z, b)**2 - a*a)/2 - a*length
               for (a, b), length in zip(gaps, d))
    assert area == sum(u*u for u in d)/2 <= z*sum(d)/2
    print("OK", count, "exact scalar tests and clipped loss integration")


if __name__ == "__main__":
    run()
