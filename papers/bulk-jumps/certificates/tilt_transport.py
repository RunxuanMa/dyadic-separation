"""Independent finite checks for TiltTransport.  All comparisons are integers.

Use unit basis vectors at sixty degrees, with coordinates divided by d.
max(|u|,|v|,|u+v|) dominates the Euclidean norm in these coordinates.
The coefficient 1/2 tested on small grids is NOT a universal bound.
"""

from itertools import product


def norm2(a, b):
    return a*a + a*b + b*b


def blocked(d, x, y):
    # Each coordinate in the open unit disk has modulus < 2/sqrt(3).
    return frozenset((u, v) for u in range(x//d-2, x//d+3)
                     for v in range(y//d-2, y//d+3)
                     if norm2(x-u*d, y-v*d) < d*d)


def best(d, points, labels, num=1, den=2):
    """Maximize den * total depth gain - num * total hexagonal distance."""
    full = (1 << len(points)) - 1
    state = [None] * (full+1)
    state[0] = 0
    for a, b in labels:
        c = []
        for x, y in points:
            u, v = x-a*d, y-b*d
            c.append(den*v - num*max(abs(u), abs(v), abs(u+v)))
        for mask in range(full, 0, -1):
            m = mask
            while m:
                bit = m & -m
                prior = state[mask ^ bit]
                if prior is not None:
                    candidate = prior + c[bit.bit_length()-1]
                    if state[mask] is None or candidate > state[mask]:
                        state[mask] = candidate
                m ^= bit
    assert state[-1] is not None
    return state[-1]


def run(d, r):
    assert 4*r < 3*10**2
    pool = [(u, v) for u, v in product(range(-10, 11), repeat=2)
            if norm2(u, v) <= r]
    compatible = [sum(1 << k for k, (x, y) in enumerate(pool[:i])
                      if norm2(x-u, y-v) >= d*d)
                  for i, (u, v) in enumerate(pool)]
    labels = [blocked(d, *p) for p in pool]
    checked = tied = 0

    def recurse(remaining, points, available):
        nonlocal checked, tied
        if points:
            checked += 1
            gap = best(d, points, available)
            assert gap >= 0
            if gap == 0 and any(u % d or v % d for u, v in points):
                tied += 1
        while remaining:
            i = remaining.bit_length()-1
            remaining ^= 1 << i
            recurse(remaining & compatible[i], points + [pool[i]],
                    available | labels[i])

    recurse((1 << len(pool))-1, [], frozenset())
    return checked, tied


if __name__ == "__main__":
    for denom, radius2, total, ties in [(2, 7, 8938, 0), (3, 13, 25683, 65),
                                        (4, 20, 22528, 121)]:
        count = run(denom, radius2)
        assert count == (total, ties)
        print(denom, radius2, count)
    # X = (physical x=1/2, depth y=1/6). No lower adjacent label.
    candidates = blocked(12, 5, 2)
    assert candidates == {(0, 0), (1, 0), (0, 1)}
    assert best(12, [(5, 2)], candidates) < 0
    assert all(2*(2-12*v) < 0 or
               (2*(2-12*v))**2 < norm2(5-12*u, 2-12*v)
               for u, v in candidates)
    print("One point refutes coefficient 1/2 even for Euclidean distance.")
