"""Finite, exact tests for the step seams in StepSeams and ArcPower.

The geometry is the full labelled wedge before taking the highest scoring
subset.  We check the displacement recurrence against all six neighbours,
including all possible anchored exterior contacts.  Integer displacement
units use a common small factor which cancels in the projections.
"""
from random import Random


DIRECTIONS = [(1, 0), (-1, 0), (0, 1), (-1, 1), (0, -1), (1, -1)]


def case(h, start, trial, rng):
    # A convex profile with slope <= 1/10, roughly 6 or 7 jumps.
    width = 128*h
    floor_profile = [(i*i)//(20*width) for i in range(width)]
    offset = rng.randint(-30, 30)
    levels = [(i*i)//(20*width*h) for i in range(width)]
    jump = []
    for k in range(levels[-1]):
        lo = levels.index(k)
        hi = levels.index(k+1)
        jump.append(rng.randrange(lo+(hi-lo)//4, hi-(hi-lo)//4))
    shift = rng.randint(2*h, 3*h)
    base = [offset-shift+h*sum(x <= i for x in jump)
            for i in range(width)]
    upper = [offset+u+4 for u in floor_profile]
    assert all(h <= f+offset-j <= 4*h for f, j in zip(floor_profile, base))
    bins = [rng.randrange(1001) if rng.randrange(4) else 0
            for _ in range(width//h)]
    # As in the proof use a fixed enlargement. Coordinates are integer.
    def nearby(i, t):
        return max(bins[max(0, (i-t)//h):1+(i+t)//h])
    horizontal = {}
    for x in jump:
        for j in range(base[x-1]-5, base[x]+6):
            horizontal[j] = max(horizontal.get(j, 0), 2*nearby(x, 20))

    def move_x(j):
        return -horizontal.get(j, 0)

    active = set()
    # Cutting into segments, near the jump or at the end.
    l = start
    r = width-rng.randrange(2*h)
    for i in range(l, r):
        for j in range(base[i], upper[i]+1):
            active.add((i, j))
    delta = {}
    for i, j in sorted(active, key=lambda p: p[1]):
        b = 4*(nearby(i, 10) + abs(move_x(j)))
        for k in (i, i+1):
            if (k, j-1) in active:
                a = delta[k, j-1][1] + abs(move_x(j)-move_x(j-1))
                b = max(b, a)
        delta[i, j] = (move_x(j), b)

    assert max(abs(a)+b for a, b in delta.values()) < 100000
    # With unit 10^(-8), all displacements are < .001.
    inside = exterior = right = 0
    for i, j in active:
        dx, dy = delta[i, j]
        for s, t in DIRECTIONS:
            u, v = i+s, j+t
            if (u, v) in active:
                ux, uy = delta[u, v]
                # Projection times 10.  Use 4/5 <= sqrt(3)/2 <= 9/10.
                term = t*(uy-dy)
                dot = 5*(2*s+t)*(ux-dx) + (8 if term >= 0 else 9)*term
                assert dot >= 0
                inside += 1
                continue
            if i-l < 6 or r-i < 6 or v > upper[u]:
                # End buffer or empty sky.
                continue
            assert v < base[u]
            term = -t*dy
            dot = -5*(2*s+t)*dx + (8 if term >= 0 else 9)*term
            assert dot >= 10*bins[u//h], (i, j, s, t, dot)
            exterior += 1
            if t == 0:
                assert s == 1 and u in jump
                right += 1
    assert right > 0
    return len(active), inside, exterior, right


if __name__ == "__main__":
    rng = Random(195763)
    res = [case(h, k, i, rng) for h in (5, 10, 20, 40)
           for i, k in enumerate((0, 1, h+4, 3*h-1))]
    print("cases, labels, directed inner checks, outer checks, jump checks")
    print(len(res), *(sum(col) for col in zip(*res)))
