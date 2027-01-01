"""Finite tests for ChannelClose, ChannelRelay, ChannelBand, ChannelTotal and ChannelScale.

Integer lattice units throughout.  These are consistency tests, not a proof
of optimality, convergence of traces, or the existence of a jump.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


counts = Counter()


def turn(start, end, steps):
    """Explicitly count the left and right steps of a wall-safe walk."""
    left, residue = divmod(start + steps - end, 2)
    assert residue == 0 and 0 <= left <= min(start, steps)
    right = steps - left
    assert start - left + right == end
    return start - left


def advance():
    # Span is 2a/h and can be odd. No convention about a central row.
    for span in range(5, 45):
        for first in (0, 1):
            for x in range(first, span, 2):
                for y in range((span - first) % 2, span - x, 2):
                    counts["initial pairs"] += 1
                    for j in range(1, span // 2 + 1):
                        length = span - 2*j
                        left, right = x+j, y+j
                        if left + right >= length:
                            assert left + right - length in (0, 2)
                            wall = turn(left, right, length)
                            counts["turned at wall"] += wall == 0
                            counts["turned off wall"] += wall > 0
                            break
                        assert j <= left < length-j and j <= right < length-j
                        counts["strict advances"] += 1
                        # Distances from the new gate are counted from its
                        # own side; the last layer may be half a step away.
                        for steps in range(max(0, (length+1)//2-j), length//2+1):
                            lo = length - steps - j
                            hi = steps + j
                            for start in (left, right):
                                for target in range(lo+(start+steps-lo) % 2, hi+1, 2):
                                    turn(start, target, steps)
                                    counts["central samples"] += 1
                                    counts["half-step samples"] += length % 2
                    else:
                        raise AssertionError("first crossing missing")


def check_column(r, p, q, drops):
    e = [max(0, p[k]-p[k-1]) for k in range(1, r+1)]
    assert all(a >= b for a, b in zip(p, q))
    assert all(a <= b for a, b in zip(q, q[1:]))
    assert p[0] == q[0] and p[-1] == q[-1]
    total = sorted(drops, reverse=True) + [0]*(r+1)
    assert len(drops) <= r
    for k in range(r+1):
        assert p[k]-q[k] <= sum(e[:k])
        # Worst batch of any given size after k. Right-hand side of
        # the local test excludes input gates too late to reach it.
        allowed = sorted(drops[:max(0, len(drops)-k)], reverse=True)
        tail = sorted(e[k:], reverse=True)
        eq = cap = 0
        for i, value in enumerate(tail, 1):
            eq += value
            if i <= len(allowed):
                cap += allowed[i-1]
            assert eq <= cap
            assert p[k]-q[k]+eq <= sum(total[:k+i])
            counts["suffix and terminal tests"] += 1
            counts["mixed positive tests"] += p[k] > q[k] and eq > 0
    counts["split columns"] += sum(x > 0 for x in e) > sum(x > 0 for x in drops)
    counts["columns"] += 1


def columns(bottom, phase, rng):
    # Sweep in the opposite slant coordinate x+k. Generate one legal
    # realization, then independently test the step and equality rules.
    drops = []
    prev = []
    for col, base in enumerate(bottom):
        r = phase + 2*col
        if col:
            drops.append(max(0, bottom[col-1]-base))
        p, q = [base], [base]
        for k in range(1, r):
            old = prev[k][0]-prev[k][1] if k < len(prev) else 0
            extra = max(0, prev[k-1][0]-q[-1]-old)
            if k > 1 and p[-1]-q[-1] > prev[k-1][0]-prev[k-1][1]:
                extra = 0
            jump = rng.choice((0, 0, extra, rng.randint(0, extra)))
            q.append(q[-1]+jump)
            p.append(max(prev[k-1][0], q[-1]+old))
        if r:
            p.append(q[-1])
            q.append(q[-1])
        for k in range(1, r):
            old = prev[k][0]-prev[k][1] if k < len(prev) else 0
            assert p[k]-q[k] >= old
            assert min(p[k]-prev[k-1][0], q[k]-q[k-1]) == 0
            if p[k]-q[k] > old:
                assert p[k] == prev[k-1][0] and q[k] == q[k+1]
        check_column(r, p, q, drops)
        prev = list(zip(p, q))
    counts["meshes"] += 1


def band(rng):
    for _ in range(60):
        cones = [(rng.randrange(10), rng.randrange(-6, 8), rng.randrange(5))
                 for _ in range(5)]

        def field(x, t):
            return max(c+s*(t-abs(abs(x)-a)) for a, c, s in cones)

        weights = {(x, t): rng.randrange(10) for x in range(-6, 11)
                   for t in range(-6, 7) if (x+t) % 2 == 0}
        lhs = rhs = 0
        for t in range(-7, 9):
            for x in range(-8, 13):
                if (x+t) % 2:
                    continue
                slope = field(x-1, t+1)-field(x, t)
                assert slope >= max(0, field(x-2, t)-field(x, t))
                lhs += 2*weights.get((x, t), 0)*slope
                rhs += 2*field(x, t)*(weights.get((x+1, t-1), 0)-weights.get((x, t), 0))
                counts["directed differences"] += 1
        assert lhs == rhs
        counts["summations by parts"] += 1

    # A uniform limit can have bounded derivatives and concentrated drops.
    for n in range(2, 60):
        # Along one row, x=i/n^2, t=0, heights in units 1/n.
        b = [(-i)//n for i in range(n*n+1)]
        delta = [l-r for l, r in zip(b, b[1:])]
        assert sum(delta) == n and sum(x > 0 for x in delta) == n
        counts["staircases"] += 1


def terminal():
    for b in product(range(3), repeat=4):
        for t in product(range(3), repeat=4):
            a = sum(max(0, z-v) for z, v in zip(b, b[1:]))
            a += sum(max(0, v-z) for z, v in zip(t, t[1:]))
            for i in range(3):
                for j in range(3-i):
                    if b[i] > t[j]:
                        assert t[-1]-b[-1] <= a-(b[i]-t[j])
                        counts["reversed terminal pairs"] += 1


def staircase():
    # Only the modified part around the tip. A conservative inscribed
    # diamond of slope 17/10, slightly eroded, is enough for this test.
    assert 17**2 < 3*10**2 and 2*17*4 > 13*10
    assert 25*100 > 16*131
    s_hi = Fraction(1733, 1000)
    assert s_hi*s_hi > 3
    area = 2*3*Fraction(14, 4)
    cost = Fraction(5, 4)*2*s_hi*Fraction(101, 100)*area
    assert area == 21 and cost < 92 < 1400*Fraction(7, 100)
    for width in (32, 48, 64):
        d = 101*width
        radius = d + 5*width//4
        q0 = d - 2*width
        t0 = d - 3
        high = d + width
        xmax = radius-q0+6

        def values(x, w):
            z = abs(w)
            if z > high or 10*abs(x) <= 17*(d-z)-2:
                return None
            j = (1 if w < 0 else -1)*int(z >= q0 and abs(x) <= radius-z)
            a = int(x >= (0 if z < t0 else z-radius))
            n = int(w > -t0)+int(w >= t0)
            return j, a, n

        for side in (-1, 1):
            for w in range(q0-3, high+1):
                w0 = side*w
                for x in range(-xmax, xmax+1):
                    cur = values(x, w0)
                    if cur is None:
                        continue
                    j, a, n = cur
                    for dx, dw in ((-1, 1), (1, 1), (2, 0)):
                        dest = values(x+dx, w0+dw)
                        if dest is None:
                            continue
                        j1, a1, n1 = dest
                        if dw:
                            assert j1 >= j and n1 >= n
                            if a1 != a:
                                assert j1 > j or n1 > n
                                counts["diagonal step changes"] += 1
                                counts["offset by N"] += j1 == j
                        elif a1 != a:
                            assert a1 > a and abs(j1-j) == 1 and w >= t0
                            counts["horizontal step changes"] += 1
                        counts["tip steps"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    rng = Random(104729)
    advance()
    for phase in (0, 1):
        for row in product(range(3), repeat=5):
            columns(row, phase, rng)
        for _ in range(180):
            columns([rng.randint(-18, 18) for _ in range(14)], phase, rng)
    band(rng)
    terminal()
    staircase()
    assert counts["turned at wall"]+counts["turned off wall"] == counts["initial pairs"]
    assert min(counts.values()) > 0
    print(dict(counts))
