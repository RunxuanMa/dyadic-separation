"""Regression of mixed atomic and linear interpolation for PairedTests.

Only order and mass identities on artificial inputs are checked. Each
W is represented in units of 1/L, allowing integer interpolation.
"""

from bisect import bisect_right
from math import lcm
from random import Random

assert __debug__


def trial(rng, period=24):
    h = rng.randint(4, 10)
    q = rng.randint(1, h-1)
    s = sorted([0]+[rng.randrange(period+1) for _ in range(h-1)])
    a = rng.randint(1, 27)
    J = rng.randint(33, 63)
    gap = J+a

    def site(i):
        return s[i % h]+(i//h)*period

    knots = sorted([0]+rng.sample(tuple(range(1, period)), 5)+[period])
    lengths = [v-u for u, v in zip(knots, knots[1:])]
    L = 8*lcm(3, *lengths)
    # A periodic step lifted between 0 and 1. Start with a
    # vertically ordered function and clip it at every knot.
    offset = rng.randrange(2*period)
    change = rng.randint(1, period)
    ramp = rng.randint(1, 4)

    def clip(i, t2, w):
        lo = max(-L*t2//2, L*(site(i-q+1)-a))
        hi = max(-L*t2//2, L*site(i))
        return min(L*J-L*t2//2, max(lo, min(w, hi)))

    def W(i, t):
        turn, t0 = divmod(t, period)
        z = offset+((i+h*turn)*period//h)-turn*period
        # z independent of turn, whereas W must rise by one period
        # on moving one full turn back in time. The convex combination
        # below obeys both orders and the common lift.
        w = L//4*((4-ramp)*z-ramp*period*(turn+(t0 >= change)))
        return clip(i, 2*t, w)

    def pos(t2):
        turn, rem = divmod(t2, 2*period)
        idx = bisect_right(knots, rem//2)-1
        return knots[idx]+period*turn, lengths[idx]

    def U(i, t2, before=False):
        t, n = pos(t2)
        w0, w1 = W(i, t), W(i, t+n)
        d2 = t2-2*t
        if n < 5:
            w = w1 if d2 > n or (d2 == n and not before) else w0
        else:
            num = d2*(w1-w0)
            assert num % (2*n) == 0
            w = w0+num//(2*n)
        return L*t2//2+clip(i, t2, w)

    count = atoms = mass = 0
    for i in range(h):
        left, right = -site(i), gap-site(i-q+1)
        for turn in range(-1, 5):
            for t, n in zip(knots, lengths):
                t += turn*period
                if t > right or t+n < left:
                    continue
                assert U(i, 2*t) == W(i, t)+L*t
                assert U(i, 2*(t+n)) == W(i, t+n)+L*(t+n)
                before = U(i, 2*t)
                total = 0
                for d in range(1, 2*n+1):
                    x = 2*t+d
                    b, v = U(i, x, True), U(i, x)
                    assert before+L//2 >= b >= v
                    assert U(i-1, x) <= v
                    assert U(i+h, x-2*period) == v
                    assert 0 <= v <= L*J
                    if x <= 2*left:
                        assert v == 0
                    if x >= 2*right:
                        assert v == L*J
                    if b != v:
                        assert n < 5 and d == n and 2*left < x < 2*right
                        atoms += 1
                    if 2*left < x <= 2*right:
                        total += L//2-v+before
                    before = v
                    count += 1
                assert total == L*max(0, min(t+n, right)-max(t, left)) - (
                    W(i, t+n)+L*(t+n)-W(i, t)-L*t)
                mass += total
    assert mass == L*sum(a+site(i)-site(i-q+1) for i in range(h))
    return count, atoms


if __name__ == "__main__":
    rng = Random(7701753)
    totals = [trial(rng) for _ in range(270)]
    print("tables, samples, atomic drops:", len(totals),
          sum(t[0] for t in totals), sum(t[1] for t in totals))
