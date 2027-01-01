"""Rational regression checks for rank shifts and smoothing.

The cosine/sine test uses a finite reflected box kernel on a grid.
The continuous estimates in the proofs do not assume this mesh.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

from slope_projection import dot


def powers():
    tested = 0
    u, w, U = Q(14, 75), Q(47, 75), Q(61, 75)
    A = 4*u-1
    tiny, H = Q(1, 5), Q(7, 25)
    phi, rho = -Q(9, 200), Q(3, 8)
    J = (H+A)/2
    assert J == Q(1, 75)
    assert A+J-U == -Q(79, 75)
    assert tiny+A < 0 and H < 2*phi+rho and H < U
    assert J+tiny/2 == Q(17, 150)
    assert 1+H == Q(32, 25)
    assert w-tiny+rho/2-Q(1, 2) == Q(137, 1200)
    for d in (Q(0), Q(1, 10000)):
        nu, zeta = Q(14, 25)+10*d, d/100
        for near, v in ((True, u), (True, zeta), (False, zeta), (False, Q(0))):
            B, a, t = zeta+2*v, -1+4*v, -1+6*v
            z = [-nu-3*v, -2+4*v, Q(-4)] if near else [-nu, Q(-2)]
            ex = [B-1+2*v, a, 4*v-Q(9, 10), 5*v-1, B-1+v, 2*a+v]
            for j in z:
                ex.extend([B+j, 6*v+j, 1-2*v+a+j, 1+B+a+j, 1+t+j,
                           Q(1, 2)+Q(3, 2)*B+j])
                if near and v == u:
                    assert j+Q(28, 25) <= -7*d
            for term in ex:
                assert term <= -3*d, (d, v, term)
                tested += 1
        for term in (2*u-nu, w-nu-Q(3, 20), w-2+Q(1, 5),
                     Q(11, 20)-nu, Q(9, 20)+zeta-Q(4, 5), A+(1-U)/2,
                     rho+2*u+zeta-U, w-U):
            assert term <= -3*d
            tested += 1
        for margin, beta in [(Q(9, 20), Q(1, 20)), (Q(23, 50), Q(1, 20)),
                             (Q(19, 50), Q(1, 10))]:
            assert 2*margin+beta < 1 and margin+zeta < 1-margin
            tested += 1
        num = max(w-H, (1-H)/2, Q(27, 50)-tiny, Q(23, 50)+zeta-tiny)
        assert num == Q(9, 25)
        assert num+w < 1 and num/3 == Q(3, 25)
        for j, k in product([-nu-3*u, -2+4*u, Q(-4)], [Q(-1), Q(-4, 5)]):
            assert U+2*k < k/2 and H+tiny+k < 0
            small = max(tiny+Q(1, 2)-U, w+k, w+tiny+(k-U)/2)
            assert small <= Q(1, 25)
            middle = J+max(w-3, (k+tiny+1)/2)
            tall = max(w-tiny+rho/2, phi/2+max(w, (H+1)/2),
                       w+A/2, w+max(0, H-tiny, (U+k)/2)-rho/2)
            assert tall-Q(1, 2) == Q(47, 400)
            for cost in (Q(0), small, middle, tall+k/2, (1+k)/2, (1+k+num)/3,
                         Q(31, 50)+k/2, num-Q(6, 25),
                         num+(Q(19, 50)+zeta+k)/2):
                assert j+cost-k <= -3*d, (j, cost, k)
                tested += 1
    assert Q(14, 25)-Q(1, 9) == Q(101, 225)
    return tested


def delta(v):
    return [y-x for x, y in zip(v, v[1:])]


def box(v, r, odd):
    n = len(v) if odd else len(v)-1
    def at(t):
        t %= 2*n
        if odd:
            return v[t] if t < n else -v[2*n-1-t]
        return v[min(t, 2*n-t)]
    return [sum(at(i+s) for s in range(-r, r+1))/Q(2*r+1)
            for i in range(len(v))]


def mix(v, w, p):
    return [(1-p)*x+p*y for x, y in zip(v, w)]


def checks():
    rng = Random(902817)
    count = 0
    for n in (3, 7, 19):
        for r, lam in product((1, 2, n-1), (Q(1, 2), Q(1, 9983))):
            def op(v, odd):
                t = box(v, r, odd)
                return mix(box(t, r, odd), v, lam)
            def ip(v, w):
                return dot(v, op(w, True))
            w = [Q(rng.randint(-14, 14)) for _ in range(n+1)]
            old = ip(delta(w), delta(w))
            for i in range(22):
                y = [Q(rng.randint(-40, 40)) if i % 4 else Q(1)
                     for _ in range(n+1)]
                Y = Q(rng.randint(-5, 5))
                v = [a-Y*j/n for j, a in enumerate(y)]
                dv, dw = delta(v), delta(w)
                a, b = ip(dv, dw), ip(dv, dv)
                assert a == ip(dw, dv)
                assert delta(op(v, False)) == op(dv, True)
                assert lam*dot(dv, dv) <= b <= dot(dv, dv)
                p = -a/(b-a) if a < 0 else Q(0)
                w = mix(w, v, p)
                e = delta(w)
                new = ip(e, e)
                assert new+p*p*b == (1-p)**2*old
                assert ip(dv, e) >= 0 and (p == 0 or ip(dv, e) == 0)
                old = new
                sw = op(w, False)
                se = delta(sw)
                assert dot(se, se) <= new
                # Full force work when subtracting a linear rank shift.
                assert dot(delta(y), se) == ip(dv, e)+Y*(sw[-1]-sw[0])/n
                assert min(w) <= min(sw) and max(sw) <= max(w)
                count += 1
    return count


if __name__ == "__main__":
    print(powers(), "powers,", checks(), "exact shift / reflection / projection tests")
