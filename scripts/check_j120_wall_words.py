"""The boundary of a 120-site small-covering packing, using rational arithmetic.
Run with python3 -S -B scripts/check_j120_wall_words.py from the repository root.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial

# All trig function arguments are degrees between zero and 90.
PI_LO = F(3141592653589793, 10**15)
PI_HI = F(3141592653589794, 10**15)


def trig(angle, odd, upper):
    # cosine decreases, sine increases. Use alternating partial sums.
    assert 0 <= angle <= 90
    x = F(angle, 180)*(PI_HI if odd == upper else PI_LO)
    return sum((-1)**j*x**(2*j+odd)/factorial(2*j+odd)
               for j in range(11 if upper else 10))


def sinlo(a):
    return trig(F(a, 10), 1, False)


def coslo(a):
    return trig(F(a, 10), 0, False)


def sinhi(a):
    return trig(F(a, 10), 1, True)


def coshi(a):
    return trig(F(a, 10), 0, True)


def bounds():
    l = F(9643434, 10**6)
    r = F(595501, 10**6)  # also accommodates a small outward perturbation
    assert 2*r*coshi(329) < 1
    t = F(647, 1000)
    assert 4*r*r-1 < t*t
    assert 2*sinlo(155)+sinlo(68) > t
    assert 2*sinlo(297) > t+sinhi(187)
    assert sinlo(187)+2*sinlo(100) > t
    assert 2*sinlo(200) > t and 2*sinlo(113)+sinlo(200) > t
    assert 7*2*r < l-2*r and 12 > 2*r*l and 11*coslo(200) > l
    assert F(618, 1000)**2+F(618, 1000) < 1

    # Interior sectors and the two wall sector widths.
    assert 2*F(72, 100)*sinhi(438) < 1
    for theta, w in [(109, F(72, 100)), (150, F(64, 100))]:
        assert sinlo(600-theta) > w
        assert 2*w*sinhi(theta) < 1
        a = coslo(600+theta)
        assert 9*a*a > (4*w*w-1)*(1-a*a)
        assert 10*coslo(theta) > l and 14 > 2*w*l
    # Two distinct sites at depths <=.72 from two adjacent walls would
    # have angle in (43,47) degrees up to reflections.
    assert (1-F(72, 100)**2)*coslo(430)**2 > F(72, 100)**2*sinhi(430)**2
    print("angle and length bounds checked")


V = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def sequences():
    # Entries are signed turns in units of 60 degrees, starting at a corner.
    for first in (1, 2):
        for length in range(8, 12):
            for z in (0, -1, 1):
                if z == 0 and length == 11:
                    continue
                yield (first,)+(tuple(z*(-1)**j for j in range(length-1)))


def motion(d, word):
    a = x = y = 0
    for turn in word:
        d += turn
        u, v = V[d % 6]
        a += x*v-y*u
        x += u
        y += v
    return x, y, a, d % 6


def run():
    words = list(sequences())
    table = {(i, w): motion(i, w) for i in range(6) for w in words}
    res = set()
    for w in product(words, repeat=4):
        if w != min(w[i:]+w[:i] for i in range(4)):
            continue
        if sum(map(sum, w)) != 6:
            continue
        x = y = a = d = 0
        for s in w:
            u, v, b, d = table[d, s]
            a += b+x*v-y*u
            x += u
            y += v
        if x == y == d == 0 and a+sum(map(len, w)) == 238:
            z = min((w[i:]+w[:i] for i in range(4)), key=lambda v: len(v[0]))
            res.add(tuple((s[0], len(s), s[1]) for s in z))
    print("words per wall", len(words), "closed types", sorted(res))
    assert res == {((1, 9, 0), (2, 11, -1))*2, ((2, 9, 0), (1, 11, 1))*2}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    bounds()
    run()
