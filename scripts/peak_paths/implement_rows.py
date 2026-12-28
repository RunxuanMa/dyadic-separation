"""Integer checks of the row lift and the invisible-run argument.

The trial profiles are synthetic. They exercise both signs of short
penalties and have a negative long label paired with a positive one.
"""
from bisect import bisect_left
from itertools import product
from math import gcd

assert __debug__


def grid(b, h, exponent, R):
    q, r = b-h, h//2
    p = -pow(q, -1, h) % h
    M, k = b, h
    for _ in range(exponent):
        M, k = 2*M+3*k, M+2*k
    assert gcd(M, k) == 1 and 3*k*k-M*M == 3*h*h-b*b
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    E = h*Z-p*N
    assert T*T % N == 1 and T*Z % N == Z
    # First half is one exact T-chain. Aim for the midpoint of
    # the high interval just before its last site.
    c0 = Z//2-(19*E)//100
    target = c0+(r-1)*T-(31*E)//100
    for offset in range(20000):
        c = c0+offset
        if (T*c-target+E//20) % N < E//10:
            break
    else:
        raise AssertionError("failed angular placement")
    assert E > 100*(offset+h+R+10)
    c2 = -1-c-(r-1)*T
    sites = [(u+i*T) % N for u in (c, c2) for i in range(r)]
    assert len(set(sites)) == h

    # At the selected high link use a two-step gap instead of one.
    mid = r//2
    profile = [max(-R, i-mid) if i < mid else min(R, i-mid+1)
               for i in range(r)]
    A = 2000 + 2*R + 1
    x = {}
    for i in range(r):
        for j in range(-R, R+1):
            a = (c+i*T+j) % N
            assert a not in x and N-1-a not in x
            x[a] = x[N-1-a] = 1 + 2000*(profile[i] == j)

    labels = sorted(x)
    weights = [0]
    for i in labels:
        weights.append(weights[-1]+x[i])
    assert weights[-1] == h*A

    def cum(j):
        a, i = divmod(j, N)
        return a*weights[-1]+weights[bisect_left(labels, i)]

    def H(j):
        return cum(j+T)-cum(j)-A*p

    def Y(j):
        return cum(j+Z)-cum(j)-A*p

    def long_pair(j):
        return Y(j)+Y(j*T)

    rows = {}
    adverse = gains = costs = clashes = partial = 0
    for u, offsets in ((c, profile), (c2, [-j for j in reversed(profile)])):
        def vec(j):
            return [0]+[min(2*R+1, max(0, j+R))+2000*(j>l)
                        for l in offsets]+[A]
        for j in range(-R, R+1):
            v, w = vec(j), vec(j+1)
            base = (u*T+j*T) % N
            extra = []
            for i in range(-1, r):
                step = (u+j+i*T) % N
                dual = (base+i) % N
                assert step not in rows and step*T % N == dual
                d = v[i+2]-v[i+1]
                rows[step] = d
                assert H(step) == d and Y(step) == w[i+2]-v[i+1]
                assert Y(dual) in (0, A) and long_pair(step) > 0
                if Y(step) < 0:
                    assert Y(dual) == A
                    adverse += 1
                extra.append(d*(A-d))
            if j == -R:
                continue
            # Signed jump budget in units 1/(2 A^2). Spend a
            # positive unit of strict margin at every start.
            gains += sum(extra) < 0
            costs += sum(extra) > 0
            assert sum(t+1 for t in extra) == A*A-sum(
                (b-a)**2 for a, b in zip(v, v[1:])) + r+1
            for i in range(r):
                assert long_pair(base+i) > 0
                assert long_pair(base+i-Z) > 0
                partial += 1
            if j < R:
                # Step at base-1 moves to (base-1)+T, not +Z.
                # Exactly one start can see different sides.
                affected = [i for i in range(-3, r+2)
                            if (i >= 0) != (i+Z-T >= 0)]
                assert affected == [-1] and long_pair(base-1) > 0
                clashes += 1

    checks = {(m+1-step) % N for m in x for step in (0, T, Z)}
    for i in checks | rows.keys():
        assert H(i) == H(-i-T) and Y(i) == Y(-i-Z)
        assert H(i) in (0, A) or i in rows
        assert Y(i) >= 0 or i in rows
    assert adverse == 2 and gains+costs > 0
    return len(rows), gains, costs, partial, clashes, adverse


def negative_control():
    # A site on an arithmetic quarter-period can violate the required
    # physical separation. Neither the short nor the long telescope
    # licenses treating its conjugate as an unmodified binary start.
    M, k = 5, 4
    for _ in range(6):
        M, k = 2*M+3*k, M+2*k
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T, E = Z-1, 4*Z-3*N
    c, R = Z//2-E//4+12, 12
    def y(i):
        total = 0
        for t in (0, 1):
            for d in range(-R, R+1):
                a = c+t*T+d
                for m in (a, -1-a):
                    if (m-i) % N < Z:
                        total += 1 + 2000*(d == 2*t-1)
        return total-3*(2000+2*R+1)
    step = c-T-R
    assert y(step) == y(step*T) == 1


def invisible():
    count = 0
    for m in range(1, 5):
        def update(b):
            return tuple(max(b[i], b[i-1] if i else 0) for i in range(m))

        for b in product(range(3), repeat=m):
            for c in product(range(3), repeat=m):
                for length in range(1, 6):
                    v = b
                    for _ in range(length):
                        v = update(v)
                    if any(x > y for x, y in zip(v, c)):
                        continue
                    for skip in (0, length):
                        v = b
                        for j in range(length+1):
                            w = v if j == skip else update(v)
                            if j == length:
                                w = c
                            assert all(x <= y for x, y in zip(v, w))
                            assert j == skip or all(x <= y for x, y in zip(v, w[1:]))
                            v = w
                        count += 1
    return count


if __name__ == "__main__":
    trials = [grid(b, h, j, R) for b, h in
              [(5, 4), (19, 12), (29, 18), (33, 20), (61, 36), (67, 40)]
              for j in range(5, 9) for R in (3, 7, 12)]
    print(len(trials), "profiles")
    print("entries favorable costly partial one-step negative-long")
    print(*[sum(t) for t in zip(*trials)])
    print(invisible(), "run repairs")
    negative_control()
