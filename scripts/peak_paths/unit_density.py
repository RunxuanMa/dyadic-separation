"""Integer checks for the unit density interpolation in UnitDensity.md.

The data are artificial ordered arrays. No packing optimum is asserted.
"""

from bisect import bisect_right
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
    L = 8
    walls = {t: rng.randrange(1, L*n) for t, n in zip(knots, lengths)}
    # A periodic step lifted between 0 and 1. Start with a
    # vertically ordered function and clip it at every knot.
    offset = rng.randrange(2*period)
    change = rng.randint(1, period)
    ramp = rng.randint(1, 4)

    def clip(i, x, w):
        lo = max(-x, L*(site(i-q+1)-a))
        hi = max(-x, L*site(i))
        return min(L*J-x, max(lo, min(w, hi)))

    def W(i, t):
        turn, t0 = divmod(t, period)
        z = offset+((i+h*turn)*period//h)-turn*period
        # z independent of turn, whereas W must rise by one period
        # on moving one full turn back in time. The convex combination
        # below obeys both orders and the common lift.
        w = L//4*((4-ramp)*z-ramp*period*(turn+(t0 >= change)))
        return clip(i, L*t, w)

    def U(i, x, before=False):
        turn, rem = divmod(x, L*period)
        idx = bisect_right(knots, rem//L)-1
        t, n = knots[idx]+period*turn, lengths[idx]
        u, v = W(i, t), W(i, t+n)
        a, wall = x-L*t, walls[knots[idx]]
        w = max(v, u-a)
        if a > wall or (a == wall and not before):
            w = min(w, v+L*n-a)
        return x+clip(i, x, w)

    count = atoms = crossings = mass = 0
    for i in range(h):
        left, right = -site(i), gap-site(i-q+1)
        for turn in range(-1, 5):
            for t, n in zip(knots, lengths):
                t += turn*period
                if t > right or t+n < left:
                    continue
                assert U(i, L*t) == W(i, t)+L*t
                assert U(i, L*(t+n)) == W(i, t+n)+L*(t+n)
                before = U(i, L*t)
                diffuse = atomic = 0
                if t < left < t+n or t < right < t+n:
                    crossings += 1
                for d in range(1, L*n+1):
                    x = L*t+d
                    b, v = U(i, x, True), U(i, x)
                    assert b-before in (0, 1) and b >= v
                    assert U(i-1, x) <= v
                    assert U(i-1, x, True) <= b
                    assert U(i+h, x-L*period) == v
                    assert 0 <= v <= b <= L*J
                    if x <= L*left:
                        assert v == b == 0
                    if x >= L*right:
                        assert v == b == L*J
                    if b != v:
                        assert d == walls[t % period] and L*left < x < L*right
                        atoms += 1
                        atomic += b-v
                    if L*left < x <= L*right:
                        diffuse += 1-b+before
                    before = v
                    count += 1
                total = L*max(0, min(t+n, right)-max(t, left)) - (
                    W(i, t+n)+L*(t+n)-W(i, t)-L*t)
                assert diffuse == min(total, L*n)
                assert diffuse+atomic == total
                mass += total
    assert mass == L*sum(a+site(i)-site(i-q+1) for i in range(h))
    return count, atoms, crossings


if __name__ == "__main__":
    rng = Random(7701753)
    totals = [trial(rng) for _ in range(270)]
    print("tables, samples, atomic drops, crossings:", len(totals),
          sum(t[0] for t in totals), sum(t[1] for t in totals), sum(t[2] for t in totals))
