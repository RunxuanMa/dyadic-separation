"""Outward interval checks for the numerical inputs to the twelve-site jets.

The roots and local charts are those of verify_middle and verify_tail.
A cut number j here corresponds to i = j-1 in the Lean atlas. Both
interval implementations use the same integer scale, including in out().
"""
import verify_middle as m
import verify_tail as tail
from verify_middle import check, out


def inrange(name, v, lo, hi):
    # Compare against the inner endpoints of the two rounded decimals.
    check(m.i(lo).b < v.a and v.b < m.i(hi).a)
    print(name, lo, '<', out(v), '<', hi)


# TwelveKinks.leftFloor and rightFloor, with the four root cuts omitted.
FLOORS = {
    3: (963977627, 680628078),
    4: (619971631, 1704111674),
    6: (176292760832, 908375435),
    8: (1228043557, 1147249513),
    9: (1084538930, 1064208951),
    10: (751989292, 749618494),
    11: (748746811, 1413230019),
}

# TwelveAtlas.Joins: sign * (outgoing moment - incoming moment) > bound.
GAPS = {
    3: (1, '.03491'),
    6: (-1, '.03554'),
    8: (1, '.00661'),
    9: (1, '.000161'),
    10: (1, '.00000398'),
}


def moment(points):
    # Each unordered pair occurs once, as in the ordered sum divided by two.
    return sum(m.sq(x-u) + m.sq(y-v) for j, (x, y) in enumerate(points)
               for u, v in points[:j]).v


def regular(j, left, right, score):
    for side, points, n in zip(('left', 'right'), (left, right), FLOORS[j]):
        # coeff(P,P') = -d/dt sum_{a<b} |P_a-P_b|. The band is open.
        loss = -score(points).d
        check(n*m.L < 10**7*loss.a and 10**7*loss.b < (n+1)*m.L)
        print('s'+str(j), side, 'loss', out(loss), 'floor at 10^7', n)
    if j in GAPS:
        sign, bound = GAPS[j]
        gap = moment(left) - moment(right)
        check((sign*gap).a > m.i(bound).b)
        print('s'+str(j), 'moment difference', out(gap))


def second():
    t = m.J(m.T0, 1)
    v = 1-m.F(t, t)
    r = t*t/(t*t+v*v)-m.O/4
    g = m.grad(m.ref(), 1)
    k2 = -2*(g[0]*t.v+g[1]*v.v)*m.rt(r.d)
    inrange('s2 coefficient', k2, '16.02025235', '16.02025237')


def release(s, corner):
    # Release.Input: take the two independent partials of the contact
    # function, and move only the released site for the unscaled weight.
    x = s if corner else m.F(s, m.F(s, s))
    dt = m.condition(m.J(s, 1), x, corner).d
    dx = m.condition(s, m.J(x, 1), corner).d
    weight = -m.score(m.modified(s, x, corner, m.J(0, 1))).d
    slope, opening = m.impact(s, x, corner)
    loss = -m.score(m.modified(s, x, corner, m.J(0, m.rt(opening)))).d
    if corner:
        inrange('s5 tE', dt, '-30.19672395637931', '-30.19672395637929')
        inrange('s5 xE', dx, '-2.80387112528162', '-2.80387112528160')
        inrange('s5 weightE', weight, '6.58818019029279', '6.58818019029281')
        inrange('s5 slopeE', slope, '-10.769654740587', '-10.769654740584')
        inrange('s5 openingE', opening, '8.794733927326', '8.794733927334')
        inrange('s5 coefficient E', loss, '19.53785226', '19.53785227')
        inrange('s5 firstE', loss, '19.5378522640', '19.5378522642')
    else:
        inrange('s5 tC', dt, '-17.22153838331645', '-17.22153838331643')
        inrange('s5 xC', dx, '-1.56878202928565', '-1.56878202928563')
        inrange('s5 weightC', weight, '5.21187919959567', '5.21187919959569')
        inrange('s5 slopeC', slope, '-10.977648941555', '-10.977648941553')
        inrange('s5 openingC', opening, '4.788170977014', '4.788170977021')
        inrange('s5 coefficient C', loss, '11.40457658', '11.40457660')
        inrange('s5 firstC', loss, '11.4045765877', '11.4045765879')


def middle_cuts():
    s3, s4, s5, s7 = m.roots()
    inrange('s3', s3, '.37288', '.37290')
    inrange('s4', s4, '.373408', '.373409')
    inrange('s5', s5, '.373619027965296', '.373619027965297')
    t = m.J(s3, 1)
    regular(3, m.fam(t, 0), m.fam(t, 1), m.score)
    t = m.J(s4, 1)
    left, right = m.fam(t, 1), m.fam(t, 2)
    inrange('s4 left slope', m.score(left).d, '-61.99717', '-61.99716')
    inrange('s4 right slope', m.score(right).d, '-170.41117', '-170.41116')
    regular(4, left, right, m.score)
    for corner in (False, True):
        release(s5, corner)

    # At s6 row VI is regular. Differentiate the implicit contact first,
    # then the nonzero square root, in the same chart as final_score.
    s6 = m.exact_root(m.final_score, '.37361912', '.37361914', False, 62)
    inrange('s6', s6, '.373619132118757', '.373619132118758')
    q = m.F(s6, m.F(s6, s6))
    x = m.exact_root(lambda z: m.condition(s6, z, False),
                     q-m.i('.00002'), q+m.i('.00002'), False, 93)
    slope, _ = m.impact(s6, x, False)
    t, u = m.J(s6, 1), m.J(x, slope)
    left = m.modified(t, u, False, m.rt(m.radial(t, u, False)))
    regular(6, left, m.fam(t, 0), m.score)
    return s7


def seventh(middle_root):
    # Isolate s7 separately from the two charts. stable substitutes the
    # StartVIIIScalar initial coordinate into the scalar equation.
    s = tail.isolate(tail.stable, '.38206', '.38208')
    inrange('s7 StartVIIIScalar', s, '.38206', '.38208')
    for name, value in (('middle', middle_root), ('tail', s)):
        inrange('s7 '+name, value, '.38206939566005489458', '.38206939566005489459')
    u = tail.zero(tail.J(s, 1), 0)
    inrange('s7 u', u.v, '.2247609066431640992', '.2247609066431640993')
    inrange('s7 slope', u.d, '-4.95621293652627', '-4.95621293652625')
    # The horizontal velocities of sites 0 and 6 have opposite signs.
    points = tail.branch(s, 0, quiet=True)
    motion = [(tail.J(x.v, 1 if j == 0 else -1 if j == 6 else 0), tail.J(y.v))
              for j, (x, y) in enumerate(points)]
    weight = -tail.score(motion).d
    opening = tail.rt(tail.branch(s, 0, extra=True).d)
    inrange('s7 weight', weight, '13.270289737340', '13.270289737342')
    inrange('s7 root factor', opening, '2.857301039372', '2.857301039373')
    inrange('s7 coefficient', weight*opening, '37.91721265', '37.91721267')


def tail_cuts():
    # Branch indices in verify_tail: VIII=0, IX=1, X=2, XI=4, XII=3.
    for j, a, b, lo, hi in [(8, 0, 1, '.38563', '.38564'),
                              (9, 1, 2, '.38584', '.38585'),
                              (10, 2, 4, '.38741', '.38742')]:
        def difference(s):
            return tail.score(tail.branch(s, a)).v - tail.score(tail.branch(s, b)).v
        s = tail.isolate(difference, lo, hi)
        inrange('s'+str(j), s, lo, hi)
        if j == 8:
            inrange('s8 u', tail.zero(tail.J(s, 1), b).v, '.18', '.21')
        if j == 10:
            inrange('s10 u', tail.zero(tail.J(s, 1), b).v, '.19', '.21')
        regular(j, tail.branch(s, a), tail.branch(s, b), tail.score)
    s = tail.C  # sqrt(80 - 24*sqrt(3))/16
    inrange('s11', s, '.38743', '.388')
    inrange('s11 u', tail.zero(tail.J(s, 1), 3).v, '.19', '.21')
    regular(11, tail.branch(s, 4), tail.branch(s, 3), tail.score)


def calculations():
    check(m.L == tail.L)
    second()
    seventh(middle_cuts())
    tail_cuts()
    print('All jet checks passed.')


if __name__ == '__main__':
    calculations()
