"""Replay the six-row construction, including both horizontal directions.

All grid coordinates, mass increments, window counts and correction signs
are integers. Only the proof uses a limiting rotation.
"""
from bisect import bisect_left
from math import gcd

assert __debug__
ONE = 10000
UT = [(300, 0), (1890, 301), (4995, 1891)]
UT += [(ONE-v, ONE-u) for u, v in reversed(UT)]
TAB = [(0, 0), *UT, (ONE, ONE)]


def coefficients():
    excess = []
    for j, (u, v) in enumerate(UT):
        assert 0 <= v < u <= ONE and TAB[j][0] <= u and TAB[j][1] <= v
        assert TAB[j+2][1] > u or u == ONE
        assert TAB[j][0] < v or v == 0
        a, b, c = (t*(ONE-t) for t in (u, v-u, ONE-v))
        plus = 1000
        A, C = a+plus*(a > 0), c+plus*(c > 0)
        assert min(A, C) >= 0
        assert -A-C > b+164000
        assert -(a+b+c) >= 2*83811
        excess.append((A, C))
    return excess


def make(b, h, step):
    q, r = b-h, h//2
    p = -pow(q, -1, h) % h
    c = (1+p*q)//h
    assert h == 2*r and q % 2 == 1 and r < q <= h-3
    M, k = b, h
    for _ in range(step):
        M, k = 2*M+3*k, M+2*k
    assert gcd(M, k) == 1 and 3*k*k-M*M == 3*h*h-b*b
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    E, L = h*Z-p*N, c*N-q*Z
    assert E > 0 and 27*E < 10*L < 28*E
    assert T*T % N == 1 and T*Z % N == Z
    start = Z//2-E//50000
    for t in range(start, start+2000*h):
        angle = (2*T*t+1-(2*r+1)*Z) % (2*N)
        if 80*E <= 100*angle <= 84*E:
            break
    else:
        raise AssertionError("angle not found")
    s = Z-2*t+1
    assert 3*E < 100000*s < 5*E

    # A return which raises the second angular coordinate. This explicit
    # choice is only needed to test large examples efficiently.
    n = (q+1)//2
    g = (n+5)//6
    assert n+1+2*g <= r
    for a in range(1, 2000*g):
        jump = a*q+(a*L//E)*h
        if 3*E < 100*g*((-jump*T) % N) < 5*E:
            break
    else:
        raise AssertionError("small return not found")
    sites = [t-1+i*Z for i in range(n+1)]
    pairs = []
    for j in range(g):
        i = len(sites)
        m = t-1+i*Z-(i-6*j-1+(j+1)*jump)
        assert sites[-1]+T-m > 50
        pairs.append(m)
        sites.extend((m, m+T))
    while len(sites) < r:
        sites.append(sites[-1]+T-100)
    sites = [j % N for j in sites]
    sites += [N-1-i for i in sites[::-1]]
    labels = sorted(sites)
    assert len(set(sites)) == h
    lengths = [(i+Z-j) % N for i, j in zip(sites, sites[1:]+sites[:1])]
    assert sum(lengths) == E and lengths[-1] == s
    assert lengths[r-1] > 9999*E//10000

    x = {m: ONE for m in sites}
    down = {(t+i*Z) % N for i in range(n)}
    down |= {(-T-j) % N for j in down}
    # Two lists of negatively charged starts, in conjugate order.
    direct, extra = {}, {}

    def atom(u, j, a):
        i = r+j
        a %= N
        assert a not in u and N-1-a not in u
        u[a] = u[N-1-a] = 1 if j == n-1 else 2
        u1 = (2*a+1-(2*i+1)*Z) % (2*N)
        u2 = (-2*a-1-(2*(r+q-1-j)+1)*Z) % (2*N)
        assert 4*E <= 5*u1 <= 5*E and u1+u2 == 2*(L-E)
        return u1

    for j in range(n):
        assert atom(direct, j, T*t+j*Z) == angle
    psi = {}
    rows = {}
    uv = coefficients()
    last = 0
    for d, m in enumerate(pairs):
        for i in (0, 1):
            for j in range(-1, 6):
                a = (m+i*T+j) % N
                x[a] = x[N-1-a] = TAB[j+2][i]-TAB[j+1][i]
        for j, (u, v) in enumerate(UT):
            for i, value in enumerate((u, v-u, ONE-v), -1):
                a = (m+i*T+j) % N
                assert a not in rows and (-T-a) % N not in rows
                rows[a] = rows[(-T-a) % N] = value
            off = (m+j)*T % N
            for i, val in enumerate((uv[j][0], -uv[j][1])):
                a = (off+i) % N
                assert a not in psi and -a % N not in psi
                psi[a], psi[-a % N] = val, -val
            if 6*d+j >= n:
                continue
            w = atom(extra, 6*d+j, off)
            assert (w == last-2 if j else w > last)
            last = w

    assert not (set(direct) & set(extra))
    assert all(i not in x for i in set(direct) | set(extra))
    assert all(T*i % N in down for i in direct)
    assert all(rows[T*i % N] < 0 for i in extra)
    assert all(x[i] > 0 for i in sites)
    assert sum(x.values()) == h*ONE and min(x.values()) >= 0

    def cumulative(data):
        order = sorted(data)
        prefix = [0]
        for i in order:
            prefix.append(prefix[-1]+data[i])

        def func(i):
            turns, loc = divmod(i, N)
            return turns*prefix[-1]+prefix[bisect_left(order, loc)]
        return func

    mass = cumulative(x)
    base = cumulative({m: 1 for m in labels})

    def label(i, step=Z):
        return mass(i+step)-mass(i)-ONE*p

    assert all((label(T*i) > 0 if v > 0 else label(T*i-Z) > 0)
               for i, v in psi.items() if v)
    cuts = {0, N}
    for a in set(x) | set(direct) | set(extra) | down | set(rows):
        for shift in (0, Z, T):
            cuts.add((a-shift) % N)
            cuts.add((a-shift+1) % N)
    ends = sorted(cuts)
    cells = []
    for a, b1 in zip(ends, ends[1:]):
        old = base(a+Z)-base(a)-p
        ht, hz = label(a, T), label(a)
        assert old in (0, 1) and hz >= 0 and (not old or hz > 0)
        assert ht == label(-a-T, T) and hz == label(-a-Z)
        if a in rows:
            assert ht == rows[a]
        elif a in down:
            assert ht == -ONE
        else:
            assert ht in (0, ONE)
        if not old:
            cells.append((a, b1, hz))
    assert sum(b1-a for a, b1, _ in cells) == N-E
    order = {m: i for i, m in enumerate(sites)}
    exceptions = 0
    for charge, W, eta in ((direct, 1, 0), (extra, 1, 0), ({}, 0, 1)):
        cum = cumulative(charge)
        beta = W+h*eta
        V = [0]
        for i, l in enumerate(lengths):
            V.append(V[-1]+2*E*(W*(i == r-1)+eta)-2*beta*l)
        assert V.pop() == 0

        def value(i):
            m = labels[bisect_left(labels, i % N)-1]
            u = (i-m) % N or N
            return V[order[m]]+beta*(2*u-1)-W*E*(cum(m+u)-cum(m+1))

        def odd(i):
            return value(i)-value(-i)

        integrated = 0
        for a, b1, hz in cells:
            dz = odd(a+Z)-odd(a)
            assert dz == odd(b1-1+Z)-odd(b1-1)
            if dz < 4*E*eta:
                assert charge is extra and b1 == a+1 and label(T*a) > 0
                exceptions += 1
            integrated += (b1-a)*dz
        for a in ends[:-1]:
            if a not in order:
                assert odd(a+1)-odd(a) == 4*beta-2*E*W*charge.get(a, 0)
        assert integrated == 4*E*(W*(L-lengths[r-1])+eta*(N-E))
    assert exceptions == 2*(n-g)
    return len(ends)-1, exceptions


if __name__ == "__main__":
    grids = total = count = 0
    for b, h in ((889, 514), (1419, 820), (1613, 932), (22505, 12994)):
        for step in (11, 13):
            cuts, exc = make(b, h, step)
            grids += 1
            total += cuts
            count += exc
    print(grids, "grids,", total, "cut intervals,", count,
          "exceptional horizontal starts verified")
