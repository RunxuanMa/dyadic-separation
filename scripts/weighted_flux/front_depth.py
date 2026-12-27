"""Independent index checks for the paths in FrontDepth and FrontMaxima.

All coordinates are doubled. We actually delete the full central box.
No floating-point tests of forces or optimization are used.
"""
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O.")


def check(m, n, width, reverse):
    assert 0 < m*m - 3*n*n < m//60
    d, l = m//100, 27*m//100
    H, D = n-l, 22*m//100
    b = m-n-width
    assert width <= m//1000
    assert d >= width+3
    assert a_bound(m, n)
    assert 2*H > n > 2*l
    assert b+d <= width+1+2*l-d and 2*D-H > m//10
    assert 2*H-n < m//10

    def typ(i, j):
        assert 0 <= i <= 2*m and 0 <= j <= 2*n and (i+j) % 2 == 0
        assert max(abs(i-m), abs(j-n))*500 > m
        if j < n or (j == n and not reverse):
            return int(i > j+2*width)
        return int(i >= j+2*b)

    def known(i, j):
        # Intervals forced on full rows in sections 2 and 3.
        assert j % 2 == i % 2 == 0
        x, h = i//2, j//2
        if typ(i, j):
            good = 0 <= h <= d and width+1+h <= x <= width+1+2*l-h
        else:
            good = (width+3 <= h <= l and x <= h+width) or (
                h >= l and abs(2*h-n)*250 > m and h-l <= x <= h+width)
        assert good, (m, n, width, i, j)

    def check_vertex(i, j, t):
        assert typ(i, j) == t
        if abs(j-n)*250 <= m+1000:  # |h-N/2| <= .002m+2
            r = (m+1000)//250+1
            for stop, start in ((n-r, -1), (n+r, 1)):
                if stop % 2:
                    stop += start
                for sign in (-1, 1):
                    x = i+(stop-j)*sign
                    known(x, stop)
                    # The entire segment is left of the hole and in A.
                    assert max(x, i)*500 < 499*m
                    assert max(x-stop, i-j) <= 2*width
        elif not j % 2:
            known(i, j)
        else:
            for u, v in product((-1, 1), repeat=2):
                assert typ(i+u, j+v) == t
                known(i+u, j+v)

    count = 0
    x, t = 2*(d+width), 2*d
    for stop, step in ((2*(2*d+width), -1), (2*(n-d), 1), (2*n, -1)):
        while t < stop:
            check_vertex(x, t, 0)
            t += 1
            x += step
            count += 1
        if step == -1 and t < 2*n:
            assert x == 0
    check_vertex(x, t, 0)
    assert t == 2*n
    for j in range(2*d, -1, -1):
        check_vertex(2*(2*d+width+1)-j, j, 1)
        count += j > 0

    # Both boundary rays of the interval transported across the gap.
    for j in range(2*D, 2*H+1):
        for i in [2*b+j, 2*m-2*H+j]:
            assert typ(i, j) == 1
    for j in range(2*l, 2*n+1):
        for i in [j-2*l, j+2*width]:
            assert typ(i, j) == 0

    # Along the right wall in FrontMaxima, Q can be bounded from above
    # by a stationary interval on row H. Check the limiting path.
    if width == 0:
        for j in range(2*(m//10), 2*H+1):
            assert typ(2*m-j+2*(m//10), j) == 1
        for j in range(n+1-int(reverse)):
            # x = h+1 on B. Even a down-right step through the box's
            # height range will stay far to its left.
            assert typ(j+2, j) == 1
            if abs(j-n)*500 <= m:
                assert (j+2+m//500+2)*500 < 499*m
    return count


def a_bound(m, n):
    return (5773*m < 10000*n < 5774*m and m >= 15000)


def parity():
    # The bounded-turn proof needs j and j-1 displacements after step 3.
    for m in (19, 20, 31, 32, 81):
        for x in range(m+1):
            a = {z for z in range(m+1) if abs(z-x) in (0, 2)}
            assert all(z+2 in a or z-2 in a for z in a)
            for j in range(3, 28*m//100+1):
                for y in range(max(0, x-j), min(m, x+j)+1):
                    z, k = x, j
                    if (y-x-j) % 2:
                        k -= 3
                        if abs(y-x) >= 2:
                            z += 2 if y > x else -2
                        assert z in a
                    p, q = (k+y-z)//2, (k-y+z)//2
                    assert min(p, q) >= 0 and p+q == k and z+p-q == y
                    assert z+p <= m if z <= m-z else z-q >= 0


parity()
grids = [(16477, 9513), (16839, 9722), (16574, 9569), (16936, 9778)]
edges = sum(check(m, n, a, rev) for m, n in grids
            for a in [0, 1, m//1000] for rev in [False, True])
print(f"Verified {edges:,} path edges, both middle conventions, all parities of m and N.")
print("Verified the interval endpoints and bounded-turn parity rule.")
