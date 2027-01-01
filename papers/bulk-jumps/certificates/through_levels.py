"""Exact checks for ThroughLevels §§2–3 and CutBalance §§2,5.

All real inequalities with rational constants are checked via squares,
quadratic coefficients and a finite enumeration of endpoint order types.
The last examples test abstract height flows, not equilibrium in a square.
"""
from fractions import Fraction as R
from itertools import product


def indicator(a, b, x):
    return int(a < x < b) - int(b < x < a)


def sweep():
    # Endpoints include excursions outside the wall interval and ties.
    for a, b, v, w in product(range(-2, 6), repeat=4):
        for i in range(-3, 7):
            h = R(2*i+1, 2)
            segs = [(0, v), (v, a), (b, w), (w, 3)]
            signed = sum(indicator(l, r, h) for l, r in segs)
            assert signed + indicator(a, b, h) == indicator(0, 3, h)
            pos = sum(max(0, indicator(l, r, h)) for l, r in segs)
            neg = sum(max(0, indicator(r, l, h)) for l, r in segs)
            assert pos - indicator(0, 3, h) <= neg + max(0, indicator(b, a, h))


def prices():
    a, b, L, E, p = map(R, ('.47', '.53', '1.28', '1.296', '1.515'))
    step = b-a
    assert b+a == 1 and step == R(3, 50)
    assert min(3*b, 1+b) > p and L-1 > (p-1)**2
    assert L-1 > R('.529')**2 and L-b*b > R('.999')**2
    assert R('.999') + R('.529')*(R('.529')-a)/step > p
    A = (1 + 1/step) / 2
    B = R(47, 6)
    assert A == R(53, 6)
    # d + d(d-1)/step - (1 + A(d^2-1)) = B(d-1)^2
    assert (1/step-A, 1-1/step, A-1) == (B, -2*B, B)
    # 1 + A(L-1-e^2) + e(e-a)/step = p+B(e-1/2)^2
    assert (1/step-A, -a/step, 1+A*(L-1)) == (B, -B, p+B/4)
    assert step*(p/E-1) > R('.0101')
    assert 1-E/p > R('.144')
    assert R('1.29130')-L > R('.011')
    assert R('1.29130')/2 > R('.8')**2
    assert 2/E > (1+R('.145')/R('.60'))**2


def chains():
    examples = 0
    for c in range(1, 121):
        for goal in (R('1.29131'), R('1.29590'), R('1.29599')):
            count = round(goal*c*c/2)*2
            if not count:
                continue
            E = R(count, c*c)
            q = R(c, count)
            assert abs(E-goal) <= R(1, c*c)
            # Flow divergence at nodes, computed as endpoint charges.
            div = [R(0)]*(c+1)
            heights = [R(i, c) for i in range(c+1)]
            energy = R(0)
            for i in range(c):
                d = heights[i+1]-heights[i]
                current = q*count*d
                div[i] -= current
                div[i+1] += current
                energy += q*count*d*d
                assert count*d*d == E
            assert div == [-1]+[0]*(c-1)+[1] and energy == 1
            # For a rational g use a rational parametrization of each
            # physical unit slope. Choose H=1-theta consistently:
            # g H / c = 2v/(1+v²), g(1-H) = 2 M v²/(1+v²).
            v = R(1, 10**4*c**4)
            x = (1-v*v)/(1+v*v)
            g = 2*v*(c+count*v)/(1+v*v)
            H = 2*c*v/(g*(1+v*v))
            Ephys = 2*(1-H)/g
            assert x*x+(g*H/c)**2 == 1
            assert count*(1-x) == Ephys*g*g/2
            assert (x*c/(count*H))*count*(H/c)/x == 1
            assert 0 < Ephys < E and 2*x > 1
            examples += 1
    return examples


if __name__ == "__main__":
    sweep()
    prices()
    print("Signed intervals and two-step bounds verified.")
    print(chains(), "height-flow examples verified, including exact unit slopes.")
