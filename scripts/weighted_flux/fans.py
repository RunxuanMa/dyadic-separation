"""Integer checks of ReflectedFans §2 and the determinant in §3.

Only the indexing and identities are tested here. The geometric estimates
for all sufficiently large populations are proved in the accompanying note.
"""
from itertools import product


def samples(k):
    # Independent generation of all signs and small sets of switch positions.
    blocks = []
    while (sum(blocks)+(2 << len(blocks)))*1000 <= k:
        blocks.append(2 << len(blocks))
    offsets = [sum(x*t for x, t in zip(signs, blocks))
               for signs in product([-1, 1], repeat=len(blocks))]
    assert sorted(offsets) == list(range(-sum(blocks), sum(blocks)+1, 4))
    return blocks


def verify(m, k):
    hlist = samples(k)
    h = sum(hlist)
    assert h > 0 and h*1000 <= k
    count = 0
    flags = set()
    for j in (k//10+1, k//10+2, k//8-1, k//8):
        assert k <= 10*j and 8*j <= k
        for epsilon in (-1, 1):
            mirror = k if epsilon > 0 else 0
            L = abs(mirror-j)-h
            delta = L % 2
            cuts = [t for t in range((k+99)//100, k//90+1)
                    if t % 2 == delta]
            for i in (0, m//2*2, m//2*2+2, 2*m):
                def distance(sign):
                    r = (i-m+sign*(k//2-j)) % (2*m)
                    # This integer bound is checked below at twice the index.
                    return min(r, 2*m-r)

                b = max([1, -1], key=distance) if epsilon > 0 else 1
                for signs in product([-1, 1], repeat=len(hlist)):
                    ticks = list(zip(signs, hlist))
                    for a1, a2 in product(cuts[::max(1, len(cuts)-1)], repeat=2):
                        w = i
                        y = j

                        def go(s, t):
                            nonlocal w, y
                            assert t > 0 and t % 2 == 0
                            assert w % 2 == 0 and y % 2 == j % 2
                            assert y % k != 0
                            Y = y+epsilon*t
                            # Each hole centered in a cell with half-level
                            # in this interval is far from the whole line.
                            for half in (-k, k, 3*k):
                                if 2*min(y, Y)-k//4 <= half <= 2*max(y, Y)+k//4:
                                    x2 = 2*w+s*epsilon*(half-2*y)
                                    d2 = (x2-2*m) % (4*m)
                                    d2 = min(d2, 4*m-d2)
                                    assert (d2*100)**2 > (32**2)*((2*m)**2+k*k)
                            w += s*t
                            y = Y

                        for s, t in ticks:
                            go(s, t)
                        initial = w
                        go(b, L-a1)
                        assert y == mirror-epsilon*a1
                        w -= b*2*delta
                        go(-b, a1+a2)
                        assert y == mirror+epsilon*a2
                        go(b, a1+delta)
                        assert y == mirror+epsilon*(a1+a2+delta)
                        go(-b, L-a1-a2-delta)
                        assert w == initial and y == 2*mirror-j-epsilon*h
                        for s, t in reversed(ticks):
                            go(-s, t)
                        assert w == i and y == 2*mirror-j
                        flags.add((epsilon, delta))
                        count += 1
    assert flags == set(product((-1, 1), (0, 1)))
    return count


def turns():
    # In (i, j) coordinates the six steps are in cyclic order. The
    # physical scaling of each axis is diagonal, so sums are unchanged.
    steps = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
    for a, (x, y) in enumerate(steps):
        l, r = steps[a-1], steps[(a+1) % 6]
        assert (l[0]+r[0], l[1]+r[1]) == (x, y)
        assert x**2+3*y**2 == 4
        for dx, dy in (l, r):
            assert abs(x*dy-y*dx) == 2
            assert y or dy
            # Offsets across outgoing parallel lines for different cuts.
            offsets = {t*(x*dy-y*dx) for t in range(1, 100)}
            assert len(offsets) == 99
        for parity in (0, 1):
            for j in range(50):
                # A diagonal can turn on either prescribed row parity.
                if y:
                    allowed = [t for t in range(30, 61)
                               if (j+t*y) % 2 == parity and (j+t*y) % 1000]
                    assert len(allowed) >= 14


def identities():
    for ux, uy, vx, vy in product(range(-4, 5), repeat=4):
        assert vx*vx == vx*(uy+vx)-ux*vy+(ux*vy-uy*vx)
        # Along the 3 unit edge directions, exact projections up to a
        # common factor 4. Store the coefficient of sqrt(3) separately.
        horizontal = 4*ux
        rational = ux+3*vy
        radical = uy+vx
        if horizontal == rational == radical == 0:
            assert ux == vy == 0 and uy == -vx


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    identities()
    turns()
    for width, rows in [(5042, 5822), (18817, 21728), (35113, 40545)]:
        print("m, k, paths:", width, rows, verify(width, rows))
