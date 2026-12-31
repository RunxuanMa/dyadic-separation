
"""Integer checks for switching tracks in a triangular stress.

Generate simultaneous events by adjacent interchanges, infer the whole
collision table, select a group of tracks, and reconstitute the balanced
truss before and after moving the chosen group.  Only integer arithmetic.
"""
from collections import defaultdict
from itertools import product
from random import Random


def check(p, q):
    n, m = len(p)-1, len(q[0])-1
    for i in range(1, n+1):
        assert len(p[i]) == m+1
        for j in range(1, m+1):
            assert p[i][j]-p[i][j-1] == q[i][j]-q[i-1][j] >= 0
            if i > 1:
                assert p[i][j-1] >= p[i-1][j]
            if j > 1:
                assert q[i-1][j] >= q[i][j-1]


def check_balance(p, q):
    # In (p,q) coordinates the two ascending directions and east are
    # (0,1), (-1,0), (1,1).  Each segment has unit axial load.
    n, m = len(p)-1, len(q[0])-1
    beta = defaultdict(lambda: [0, 0])

    def end(z, d, s=1):
        for k in range(2):
            beta[z][k] += s*d[k]

    def segment(x, y, d):
        if x == y:
            return
        a, b = y[0]-x[0], y[1]-x[1]
        assert a*d[1] == b*d[0] and a*d[0]+b*d[1] > 0
        end(x, d)
        end(y, d, -1)

    A, B, H = (0, 1), (-1, 0), (1, 1)

    def tr(i, j):
        return p[i][j], q[i][j]

    def bl(i, j):
        return p[i][j-1], q[i-1][j]

    for i in range(1, n+1):
        for j in range(1, m+1):
            segment(bl(i, j), tr(i, j), H)
            if j < m:
                segment(tr(i, j), bl(i, j+1), A)
            if i < n:
                segment(bl(i+1, j), tr(i, j), B)
        end(bl(i, 1), A, -1)
        end(tr(i, m), A)
    for j in range(1, m+1):
        end(tr(n, j), B, -1)
        end(bl(1, j), B)
    assert all(x == y == 0 for x, y in beta.values())


def generate(n, m, r, rng):
    a = sorted(rng.choices(range(-r, r+1), k=n))
    b = sorted(rng.choices(range(-r, r+1), k=m))
    p = [[None]*(m+1) for _ in range(n+1)]
    q = [[None]*(m+1) for _ in range(n+1)]
    for i in range(n):
        p[i+1][0] = a[i]
    for j in range(m):
        q[n][j+1] = b[j]
    for t in range(-2*r, 2*r+1):
        particles = sorted([(x, 0, i+1) for i, x in enumerate(a)] +
                           [(x-t, 1, j+1) for j, x in enumerate(b)])
        while True:
            pairs = [k for k in range(n+m-1)
                     if particles[k][1] == 0 < particles[k+1][1]]
            ties = [k for k in pairs if particles[k][0] == particles[k+1][0]]
            if not ties and (not pairs or rng.randrange(3)):
                break
            k = rng.choice(ties or pairs)
            x, _, i = particles[k]
            y, _, j = particles[k+1]
            assert p[i][j-1] == x and q[i][j] == y+t
            assert p[i][j] is None and q[i-1][j] is None
            p[i][j], q[i-1][j] = y, x+t
            particles[k], particles[k+1] = (x, 1, j), (y, 0, i)
        for x, color, i in particles:
            if color:
                b[i-1] = x+t
            else:
                a[i-1] = x
    check(p, q)
    return p, q


def change(p, q, selected, shift, rng):
    n, m = len(p)-1, len(q[0])-1
    tag = [False, *selected]
    u, v = [list(x) for x in p], [list(x) for x in q]
    for i in range(1, n+1):
        if tag[i]:
            u[i] = [t+shift for t in u[i]]
    while True:
        inv = [i for i in range(1, n) if
               (int(tag[i])-int(tag[i+1]))*shift > 0]
        if not inv:
            break
        i = rng.choice(inv)
        a, c, b = v[i-1:i+2]
        w = [0]+[max(0, b[j]-a[j+1]) for j in range(1, m)]+[0]
        u[i], u[i+1] = ([x-y for x, y in zip(u[i+1], w)],
                        [x+y for x, y in zip(u[i], w)])
        v[i] = [None]+[a[j]+b[j]-c[j]+w[j-1]-w[j] for j in range(1, m+1)]
        tag[i], tag[i+1] = tag[i+1], tag[i]
    check(u, v)
    assert v[0] == q[0] and v[n] == q[n]
    order = sorted(range(1, n+1), key=lambda i: shift*selected[i-1])
    for k, i in enumerate(order, 1):
        for j in (0, m):
            assert u[k][j] == p[i][j]+shift*selected[i-1]
    return u, v


def main():
    rng = Random(835175)
    count = 0
    for _ in range(640):
        n, m, r = rng.randint(1, 10), rng.randint(1, 9), rng.randint(1, 10)
        p, q = generate(n, m, r, rng)
        check_balance(p, q)
        masks = (product((0, 1), repeat=n) if n <= 4
                 else [rng.choices((0, 1), k=n) for _ in range(10)])
        for mask in masks:
            for z in (-1, 1):
                u, v = change(p, q, mask, z*(p[n][m]-p[1][0]+1), rng)
                check_balance(u, v)
                count += 1
    print('640 original trusses and', count, 'shifted trusses OK')


if __name__ == '__main__':
    main()
