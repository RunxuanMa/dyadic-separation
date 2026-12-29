"""Exact finite comparisons for J120-wall-gaps-zh.md."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt


def rt(q, up=False):
    assert q >= 0
    n = 10**16
    return F(isqrt(q*n*n//1)+int(up), n)


L = F('9.519696')
a, A = rt(F(3, 4)), rt(F(3, 4), True)
t = F('.169')
z = F('.941')


def initial():
    assert L > 209/rt(482)+F('1e-6')
    assert L**2-209*a/2 < F(1, 8)
    assert F(1, 4)+(A/12-(2-2*A)/4)/a < F('.256')
    assert F('14.5')+4*F('.256')-(120-L**2/a) < t
    assert F('14.5')+3*F('.256') < 120-L**2/a
    assert 14+4*F('.256') < 120-L**2/a
    assert 1-4*t*t > z*z > F('.885')
    assert 4*t*t < F('.115') and 4*t*t/(1+z) < F('.059')
    # Trigonometric estimate and saturation on the square torus.
    assert 1/(1+z) < F('.52')
    assert 4*F('.31')**2 * F('.885')*(4-F('.885')) > 1
    assert F('.52')*A+F('.31') < F('.8')
    assert F('.5')-a < -F('.8')*8*t*t
    assert F('.125') + F('.40')*F('.115') < F('.172')


def short_gaps():
    # A projected base below one, with apex projection inside the base.
    b = 2*t
    x = (A+F('.54'))/rt(1-b*b)-F('.54')
    assert a-b > 0 and x < 1
    assert rt(1-x*x)+rt(1-(x-b)**2) > 1
    # Height in the exceptional exterior case and the opposite face.
    for charge, mu, d2, p, budget in [
            ('0', '.389', '2.617', '1.62', '.22'),
            ('.27', '.298', '2.446', '1.46', '.137')]:
        charge, mu, d2, p, budget = map(F, (charge, mu, d2, p, budget))
        height = (A+2*charge*(1-z))/z
        assert height**2+mu**2 < 1
        assert z+mu > 1 and 1+z*z+2*z*mu > d2
        v = F('.885')
        assert v+p*p/v-2*mu*p < d2
        assert p*rt(d2)/4-A/2 > budget
    # Corner face with two direct wall edges.
    assert 1/(4*a) < F('.29')
    assert (1-A)/2 > F('.77')*F('.059')
    assert z/2 > F('.29')


def steps():
    assert (1-A)/2 > F('.066')
    assert F('1.14')*rt(1-F('.14')**2) > A+F('.25')
    assert F('1.5')*a > A+F('.25')
    assert 1/(1+rt(1-F('.14')**2)) < F('.51')
    assert 1-F('.51')*F('.14')*F('1.14') > 2*F('.456')
    assert F('.51')*F('.14') < F('.072')
    assert F('.64')/rt(1-F('.64')**2) < F('.834')
    assert (F('.834')+F('.072'))/2 < F('.456')
    assert 2*a-F('.906')*F('.14') > 1


def costs():
    # Branch points at lengths 1 and sqrt(3). At most one free length.
    h, upper = {}, {}
    assert L+F('.059') < 10
    for m in range(1, 10):
        cases, bounds = [], []
        for k in range(m):
            lo = L-m+1-k*(2*A-1)
            hi = L-m+1-k*(2*a-1)
            if hi < 1:
                continue
            assert lo >= 1
            if lo > 2*A:
                cost = (lo-2*A)/4
                top = (hi-2*a)/4
            else:
                assert hi < 2*a
                cost = lo*rt(4-hi*hi)/4-A/2
                top = hi*rt(4-lo*lo, True)/4-a/2
            cases.append(cost)
            bounds.append(top)
        h[m] = min(cases)
        upper[m] = min(bounds)
    print("minima for 1..9 gaps per wall, rounded down x10^6")
    print([int(h[m]*10**6) for m in range(1, 10)])
    for n, lower in [(29, F('.1398')), (30, F('.0906'))]:
        cost, counts = min((sum(h[m] for m in v), v)
                           for v in combinations_with_replacement(range(1, 10), 4)
                           if sum(v) == n)
        assert cost > lower
        assert sum(upper[m] for m in counts) < min(
            sum(h[m] for m in v) for v in combinations_with_replacement(range(1, 10), 4)
            if sum(v) == n and v != counts)
        final = lower+(n-29)*F('.066')-F('.23')*F('.059')
        assert final > F('.125')
        print(n, counts, "cost x10^6 >", int(cost*10**6), "adjusted >", final)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    initial()
    short_gaps()
    steps()
    costs()
