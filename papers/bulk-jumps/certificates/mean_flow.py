"""Exact finite regressions for MeanFlow, MeanHeights and HalfReaction.

Use clamped values of the functions, with free slopes and discontinuous
rank data. No quadrature or transcendental evaluation is involved.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def powers():
    tests = 0
    u, w, U, A = Q(1, 6), Q(2, 3), Q(5, 6), Q(-1, 3)
    for d in [Q(0), Q(1, 1000)]:
        nu, zeta = Q(1, 2)+10*d, d/100
        for near, v in ((True, u), (True, zeta), (False, zeta), (False, Q(0))):
            B, a, t = zeta+2*v, -1+4*v, -1+6*v
            z = [-nu-3*v, -2+4*v, Q(-4)] if near else [-nu, Q(-2)]
            tests_ex = [B-1+2*v, a, 4*v-Q(9, 10), 5*v-1, B-1+v, 2*a+v]
            for j in z:
                tests_ex.extend([B+j, 6*v+j, 1-2*v+a+j, 1+B+a+j, 1+t+j,
                                 Q(1, 2)+Q(3, 2)*B+j])
                if near and v == u:
                    assert j+1 <= -7*d
            for term in tests_ex:
                assert term <= -3*d, (d, v, term)
                tests += 1
        for term in (2*u-nu, w-nu-Q(3, 16), w-2+Q(1, 4),
                     Q(1, 2)+d-nu, -d, Q(1, 2)-d+zeta-Q(3, 4),
                     A+(1-U)/2, w-U, U-Q(15, 16), w-1-6*d,
                     -Q(3, 8)-A, w-Q(3, 4)):
            assert term <= -d
            tests += 1
        for j, k in product([-nu-3*u, -2+4*u, Q(-4)], [Q(-1), Q(-3, 4)]):
            for first, second in product([0, (U+k)/2], [0, (1+k)/2]):
                assert j+first+second-k <= -6*d
                tests += 1
    assert Q(1, 2)-Q(1, 9) == Q(7, 18)
    return tests


def add(v, w, c=Q(1)):
    return [x+c*y for x, y in zip(v, w)]


def mix(polys, weights):
    return [tuple(sum(t*x for t, x in zip(weights, terms)) for terms in zip(*block))
            for block in zip(*polys)]


def integrate(v, w):
    return sum(x*y/Q(i+j+1) for i, x in enumerate(v) for j, y in enumerate(w))


def deriv(p):
    return [i*x for i, x in enumerate(p) if i]


def spline(rng, length):
    v = Q(rng.randint(-7, 7), 9)
    t = Q(rng.randint(-8, 8), 5)
    ret = []
    for i in range(length):
        a = Q(rng.randint(-6, 6), 3) if i else Q(0)
        b = Q(rng.randint(-9, 9), 8) if i+1 < length else -a/3
        row = (v, t, a, b)
        ret.append(row)
        v, t = sum(row), sum(deriv(row))
    assert deriv(deriv(ret[0]))[0] == sum(deriv(deriv(ret[-1]))) == 0
    return ret


def raw(s, rho):
    ret = []
    for v, t, a, b in s:
        ret.append((v-2*rho*rho*a, t-6*rho*rho*b, a, b))
    return ret


def ordinary(v, w):
    return sum(integrate(deriv(x), deriv(y)) for x, y in zip(v, w))


def gram(v, w, rho):
    return ordinary(v, w)+rho*rho*ordinary([deriv(x) for x in v],
                                          [deriv(y) for y in w])


def jumps(v, w):
    return sum((sum(l)-r[0])*t[1] for l, r, t in zip(v, v[1:], w[1:]))


def verify():
    rng = Random(131701)
    count, signs, strong = 0, set(), 0
    for n, rho, trial in product([3, 7, 11], [Q(3, 2), Q(37), Q(207, 8)], range(12)):
        base = spline(rng, n)
        chains = [spline(rng, n) for _ in range(4)]
        weights = [Q(rng.randint(0, 10), 3) for _ in chains]
        tau = sum(weights)
        if not tau:
            continue
        mean = mix(chains, [t/tau for t in weights])
        for s in [*chains, mean]:
            assert sum(deriv(s[0])) == s[1][1] and sum(s[0]) == s[1][0]
            z = raw(s, rho)
            assert z[0][0] == s[0][0] and sum(z[-1]) == sum(s[-1])
            assert gram(s, base, rho) == ordinary(z, base)-jumps(z, base)
            count += 1
        for term in [gram(mean, base, rho), gram(base, mean, rho)]:
            assert term == gram(mean, base, rho)
        a, b = gram(mean, base, rho), gram(mean, mean, rho)
        p = -a/(b-a) if a < 0 else Q(0)
        w = mix([base, mean], [1-p, p])
        assert gram(w, w, rho)+p*p*b == (1-p)**2*gram(base, base, rho)
        assert gram(w, mean, rho) >= 0
        if p:
            assert gram(w, mean, rho) == 0
        lhs = extra = Q(0)
        for s, t in zip(chains, weights):
            v = raw(s, rho)
            # Step corrections cancel all jumps of v.
            y = []
            for block in v:
                y.append((sum(y[-1]) if y else block[0], *block[1:]))
            lhs += t*ordinary(y, w)
            extra += t*jumps(v, w)
        assert lhs == tau*gram(mean, w, rho)+extra
        signs.add(extra > 0)
        if extra < 0 and lhs < 0:
            strong += 1
    assert len(signs) == 2 and strong
    return count, strong


def dip():
    # Normal units use sqrt(3) * y, where physical row spacing becomes 3/2.
    # Lower at (...,0), middle shifts away from x=0 by t and rises by a.
    # At the origin the upper row drops by b. The slant from either
    # shifted point to that lower upper vertex remains unshortened.
    trials = 0
    for d in [10, 100, 1000, 10**6]:
        t = Q(1, d)
        a = t-t*t/3
        b = t*t/2
        assert (Q(1, 2)-t)**2+(Q(3, 2)+a)**2/3 >= 1
        assert (Q(1, 2)+t)**2+(Q(3, 2)-b-a)**2/3 >= 1
        # Other upper points have aligned reference x coordinates, raised by 3t.
        assert (Q(1, 2)-t)**2+(Q(3, 2)+3*t-a)**2/3 >= 1
        assert 6*t-b > 0 and -b < 0
        trials += 1
    return trials


if __name__ == "__main__":
    cases, neg = verify()
    print(powers(), "powers,", cases, "exact BV tests,", neg,
          "negative uncorrected works,", dip(), "single-site dips")
