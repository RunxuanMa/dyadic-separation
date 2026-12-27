"""Independent comparisons of lattice line closure and directed marks.

The coordinates of a label are (i/2, sqrt(3)*j/2). Every test is integral.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Do not disable assertions")

DIRECTIONS = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


def shifted(x, d):
    return x[0]+d[0], x[1]+d[1]


def dot(x, y):
    return x[0]*y[0]+3*x[1]*y[1]  # Four times the scalar product.


BIS = tuple(shifted(d, DIRECTIONS[(k+1) % 6]) for k, d in enumerate(DIRECTIONS))


def weight(mark):
    return tuple(sum(3**k*v[i] for k, v in enumerate(BIS) if mark & (1 << k))
                 for i in (0, 1))


VEL = [weight(j) for j in range(64)]


def local():
    assert all(dot(v, v) >= 1 for v in VEL[1:])
    assert max(dot(v, v) for v in VEL) < 4*1000**2
    for k, d in enumerate(DIRECTIONS):
        for j, v in enumerate(BIS):
            assert (dot(d, v) > 0) == (k == j or k == (j+1) % 6)
    # If only the earlier site has moved, even unit edges with zero
    # projection gain at least t^2/4 in squared length. The later site's
    # displacement at most 1000*t^2/2^16 preserves strict separation.
    assert 4*1000*4 < 2**16
    print("Checked all nonempty mark sets and six forward pairs.")


def levels(i, j, m, k):
    # The three signed distances measured in units of alpha/4.
    return 4*j-2*k, 2*(i-m)-2*j+k, -2*(i-m)-2*j+k


def example(m, k, parity, radius, expected, disk):
    grid = [(i, j) for j in range(k+1) for i in range((j+parity) % 2, 2*m+1, 2)]
    coords = {x: levels(*x, m, k) for x in grid}

    def empty(x):
        if disk:
            i, j = x
            return 16*(i-m)**2+12*(2*j-k)**2 <= 3*radius**2
        return max(map(abs, coords[x])) <= radius

    source = {x for x in grid if empty(x)}
    assert len(source) >= 2
    # Check connectedness using only unit edges.
    found = {min(source)}
    queue = list(found)
    for x in queue:
        for d in DIRECTIONS:
            y = shifted(x, d)
            if y in source and y not in found:
                found.add(y)
                queue.append(y)
    assert found == source
    order = [sorted(grid, key=lambda x: -dot(x, v)) for v in BIS]
    count = [len(source)]
    birth = {x: 0 for x in source}
    velocity = {}
    history = []
    for j in range(1, expected+2):
        hit = [set() for _ in range(3)]
        for x in source:
            for p, c in enumerate(coords[x]):
                hit[p].add(c)
        assert all(len(a) == 1+(max(a)-min(a))//4 for a in hit)
        history.append(tuple(max(abs(min(a)), abs(max(a))) for a in hit))
        by_line = {x for x in grid if sum(c in hit[p] for p, c in enumerate(coords[x])) >= 2}
        assert source < by_line
        # A separate computation by reverse recursion along each bisector.
        marks = {}
        for idx, vertices in enumerate(order):
            d1, d2 = DIRECTIONS[idx], DIRECTIONS[(idx+1) % 6]
            blocked = set(source)
            for x in vertices:
                if x in source:
                    continue
                if shifted(x, d1) in blocked and shifted(x, d2) in blocked:
                    blocked.add(x)
                    marks[x] = marks.get(x, 0) | (1 << idx)
        assert set(marks) == by_line-source
        for x, mask in marks.items():
            v = VEL[mask]
            velocity[x] = v
            birth[x] = j
            i, r = x
            if i in (0, 2*m):
                assert (m-i)*v[0] > 0
            if r in (0, k):
                assert (k-2*r)*v[1] > 0
        count.append(len(marks))
        source = by_line
    assert len(source) == len(grid) and len(history) == expected+1
    assert history[-2][0] < 2*k == history[-1][0]
    assert 4*history[-1][1] > 4*m
    for before, after in zip(history, history[1:-1]):
        assert all(abs(after[i]-(sum(before)-before[i])) <= 8 for i in range(3))
    edges = 0
    for x, v in velocity.items():
        for d in DIRECTIONS:
            y = shifted(x, d)
            if y not in velocity or birth[x] > birth[y]:
                continue
            if birth[x] == birth[y]:
                assert dot(velocity[y], d) >= dot(v, d)
                edges += int(x < y)
            else:
                assert dot(v, d) <= 0
                edges += 1
    print(f"m={m}, k={k}, parity={parity}, disk={disk}, "
          f"class sizes {count}, edges {edges:,}, projections {history}")


if __name__ == "__main__":
    local()
    for parity, disk in product((0, 1), (False, True)):
        for params in ((129, 149, 54, 3), (224, 258, 47, 4), (224, 258, 24, 5)):
            m, k, radius, expected = params
            example(m, k, parity, radius, expected, disk)
