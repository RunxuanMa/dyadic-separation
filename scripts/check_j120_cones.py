"""Rational inequalities and complete boundary-word enumeration for J120-cones-zh.
Run with python3 -S -B scripts/check_j120_cones.py from the repository root.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

from check_j120_wall_words import trig, motion


def verify_angles():
    # Angles for trigonometric bounds in this function are hundredths of a degree.
    def s(x):
        return trig(F(x, 100), True, False)

    def S(x):
        return trig(F(x, 100), True, True)

    def c(x):
        return trig(F(x, 100), False, False)

    def C(x):
        return trig(F(x, 100), False, True)

    w = F(600001, 10**6)
    k = F(664, 1000)
    l = F(1106, 1000)
    a = F(866025, 10**6)
    assert 4*a*a < 3 < 4*(a+F(1, 10**6))**2
    # Outer/inner angle bounds and chords.
    assert 2*w*S(5644) < 1 and 2*C(5644) < l
    assert 4*w*w-1 < k*k
    assert 2*F(64, 100)*trig(F(360, 7), True, False) > 1
    assert 2*trig(F(360, 7), False, True) < F(5, 4)
    assert 2*trig(F(270, 7), True, False)-1 > F(144, 10000)*F(120, 7)
    assert 3*6712+2*F(54000, 7) < 36000
    assert 7*l+2*w < F(9519, 1000)
    assert 12 > 2*w*F(9644, 1000)
    # Adjacent 4,3.
    assert s(4220) > k
    assert S(3400)*2 > l
    assert 1/(1-l*l/4) < F(121, 100)**2
    assert F(3, 2)**2*(4*w*w-1) < 1
    # m(x)=asin(max(1/2,sin(x/2))/w), x in [56.44,67.12].
    assert S(3356) < w*s(6720)
    assert C(3356)**2 < 4*F(18, 10)**2*(w*w-S(3356)**2)
    assert c(3100)**2 > 4*F(5, 4)**2*(w*w-s(3100)**2)
    assert 2*c(2288) > F(18, 10) and 5*c(1228) > 4
    for x, y in [(6200, 5912), (6500, 6350), (6712, 6711)]:
        assert s(x//2) > w*S(y)
    assert 2*s(1732)+s(420) > k
    assert 2*s(1220)+s(1219+212) > k
    assert s(1732)+s(420) > F(37, 100)
    assert 2*s(1220)+s(1400) > k
    assert F(74, 100)-l*S(160) > k
    # H steps, including a co-directed pair.
    assert 2*s(2100)-l*S(36) > k
    assert 2*s(1032)+s(2100) > k
    assert 2*s(882)+s(1950) > k*C(1950)
    assert S(1950) < F(334, 1000) and c(2136) > F(93, 100)
    assert F(106, 100)**2 > 1+F(35, 100)**2
    # 2u+v <= .664, v <= .334, 2u+1.2324v <= .70384.
    # Check all vertices of this polygon for sqrt(1-u^2)+sqrt(1-v^2).
    a0, b0, h0 = F(664, 1000), F(70384, 10**5), F(12324, 10**4)
    j = (b0-a0)/(h0-1)
    v = F(334, 1000)
    for x, y in [(0, 0), (0, v), ((b0-h0*v)/2, v),
                 ((a0-j)/2, j), (a0/2, 0)]:
        p, q, r = 1-x*x, 1-y*y, F(193, 100)
        assert p > 0 and q > 0 and 4*p*q > (r*r-p-q)**2
    # Area payments of wall steps, corners, zigzags, and fans.
    assert c(2100)**2 > F(107, 100)**2*F(3, 4)
    assert F(47, 100)*s(2288) > F(18, 100)
    assert c(1400) > F(97, 100) and s(1220) > F(21, 100)
    assert F(97, 100)*(F(37, 100)+F(21, 100))/F(866026, 10**6)-F(60, 100)*F(37, 100) > F(42, 100)
    for x in (1220, 3356):
        assert s(2*x)**2 > 3*F(237, 1000)**2
        g = s(2*x)+s(6712)
        assert g*g > 3*F(77, 100)**2
        z = F(872, 1000)-F(72, 10**4)*F(6000-x-3356, 100)
        assert g*g > 3*z*z
    for h, rate in [(l, F(6, 10)), (F(5, 4), F(1, 2))]:
        for j in range(4):
            x, y, z = [1]*(3-j)+[h*h]*j
            assert 2*(x*y+y*z+z*x)-x*x-y*y-z*z >= 3*(1+rate*j*(h-1))**2
    assert 8*F(1, 1)**6/(4*F(5, 4)**4) > F(1, 8)
    L = F(9519696, 10**6)
    assert 2*L**2/a-238 < -F(28711, 1000)
    assert 6*(F(64, 100)*L-2)**2 < 101
    # Angular registration at R<=.66.
    assert F(132, 100)*S(4920) < 1
    for angle, rw in [(1380, F(66, 100)), (1500, F(64, 100))]:
        assert s(6000-angle) > rw and 2*rw*S(angle) < 1
        assert 9*c(6000+angle)**2 > (4*rw*rw-1)*(1-c(6000+angle)**2)
        assert 10*c(angle) > L and 14 > 2*rw*L
    assert (L*482/F(209*38)+L*22*F(18, 100000)/209) < F(578, 1000)
    print("angle, length and area bounds checked")


def sequences():
    # Internal turns in units of 60 degrees. First entry is corner turn.
    for n in range(8, 12):
        for z in product((-1, 0, 1), repeat=n-1):
            if all(v == 0 for v in z):
                if n >= 10:
                    continue
            else:
                if 0 in z[1:-1]:
                    continue
                if (z[0] == 0 and z[1] != 1) or (z[-1] == 0 and z[-2] != 1):
                    continue
                if any(a == b for a, b in zip(z, z[1:])):
                    continue
            yield from [(1,)+z, (2,)+z]


def terminal(z):
    if z[-1] == 1:
        return 1220, 3356
    if z[-1] == -1:
        return -3356, -1220
    if z[-2] == 1:
        return 420, 1400
    assert not any(z)
    return -2100, 2100


@lru_cache(None)
def compatible(p, q):
    a, b = terminal(p[1:])
    x, y = terminal(q[:0:-1])
    k = 3-q[0]
    return -b-y < 9000-5644*k and -a-x > 9000-6712*k


def candidates():
    words = list(sequences())
    assert len(words) == 40
    turn = {w: sum(w) for w in words}
    values = {(w, j): motion(j, w) for w in words for j in range(6)}
    for z in product(words, repeat=4):
        if min(z) != z[0]:
            continue
        if not all(compatible(z[i-1], z[i]) for i in range(4)):
            continue
        if z != min(z[i:]+z[:i] for i in range(4)):
            continue
        q = 6-sum(turn[w] for w in z)
        if q < 0:
            continue
        d = x = y = area = 0
        for w in z:
            u, v, b, d = values[w, d]
            area += b+x*v-y*u
            x += u
            y += v
        yield z, q, x*x+x*y+y*y, area+sum(map(len, z))-238


def kind(w):
    if not any(w[1:]):
        return 'H'
    if w[1] == 0 or w[-1] == 0:
        return 'E'
    return 'Z'


def bounds(z, q, d2, b):
    n = sum(map(len, z))
    h = sorted(len(w) for w in z if kind(w) == 'H')
    zz = [w for w in z if kind(w) == 'Z']
    ee = [w for w in z if kind(w) == 'E']
    hh = sum(kind(w) == kind(z[i-1]) == 'H' for i, w in enumerate(z))
    assert all(w[0] == 1 for i, w in enumerate(z)
               if kind(w) == kind(z[i-1]) == 'H')
    if q == 2 and len(h) == 4 and n >= 34:
        # Intrinsic displacement across the two cone points.
        assert 3*b-d2 >= 2*101
        return "long"
    if q == 2 and len(h) == 4:
        assert n <= 33
    # All lower bounds here are in thousandths. The .432 per cone
    # uses only its own faces. No other rim payment unless specified.
    cost = 432*q+180*hh+sum(600*(9-m)+311 for m in h)
    if q == 2 and len(h) != 4:
        assert len(zz) == 4 and all(len(w) % 2 == 0 for w in zz)
        cost += 770*(n//2)
    if q == 1:
        if ee:
            assert len(ee) == 1 and len(h) == 3
            w, = ee
            assert len(w) == 10 and w[1] == w[-1] == 0
            cost += 770*4+420*2
        elif len(zz) == 1:
            w, = zz
            assert len(w) == 11 and len(h) == 3
            assert w[1] != w[-1]
            # Orient the zigzag so that it starts with a rising step.
            t = w[1:] if w[1] == -1 else w[:0:-1]
            assert t == (-1, 1)*5
            # The final pair uses the elementary bound.
            cost += 237+4*872+770-361
            cost += 432-106
        else:
            assert len(zz) == 2 and all(len(w) == 9 for w in zz)
            assert hh == 1 and len(h) == 2
            cost += 2*(770*4+237-361)+432
    assert cost > 1000*n-28711, (z, cost, n)
    return "area"


def replay():
    cnt = Counter()
    final = Counter()
    for z, q, d2, b in candidates():
        cnt[q] += 1
        if q == 0:
            if b or d2:
                continue
            a = tuple((w[0], len(w), w[1]) for w in z)
            assert any(a[i:]+a[:i] in [((1, 9, 0), (2, 11, -1))*2,
                                       ((2, 9, 0), (1, 11, 1))*2] for i in range(4))
            final["flat"] += 1
            continue
        assert q in (1, 2)
        if q == 1 and b != d2:
            continue
        final[q, bounds(z, q, d2, b)] += 1
    print("words after corner and turn tests", dict(cnt))
    print("after flat and one-cone conditions", dict(final))
    assert cnt == {0: 4592, 1: 544, 2: 12}
    assert final == {"flat": 2, (1, "area"): 5, (2, "area"): 8, (2, "long"): 4}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify_angles()
    replay()
