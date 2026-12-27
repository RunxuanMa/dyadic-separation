"""Exact synthetic tests for the short paths in PairedCorrection §§4-5.

These use the actual two permutations and long low intervals. The heights
are test data, not claims about a packing or an optimal score.
"""

from bisect import bisect_left
from math import gcd

assert __debug__


def check(b, h, power, length):
    M, k = b, h
    for _ in range(power):
        M, k = 2*M+3*k, M+2*k
    N = 2*M*k
    assert gcd(M, k) == 1
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    assert T*T % N == 1 and T*Z % N == Z
    q, r = b-h, h//2
    p = -pow(q, -1, h) % h
    E = h*Z-p*N
    assert E > 50*h
    t = Z//2-E//4
    sites = [(t+i*T) % N for i in range(r)]
    sites.extend(N-1-x for x in sites[::-1])
    ordered = sorted((x, i) for i, x in enumerate(sites))
    assert all((i-q) % h == j for (_, i), (_, j) in
               zip(ordered, ordered[1:]+ordered[:1]))
    left = [((2*x+1-(2*i+1)*Z+N) % (2*N))-N
            for i, x in enumerate(sites)]
    lengths = [(x+Z-y) % N for x, y in zip(sites, sites[1:]+sites[:1])]
    assert sum(lengths) == E and min(lengths) > 0
    assert all(a-2*e == d for a, e, d in
               zip(left, lengths, left[1:]+[left[0]-2*E]))

    def gap(x):
        j = bisect_left(ordered, (x, -1))-1
        a, i = ordered[j]
        return i, left[i]+2*((x-a) % N)-1

    def low(x):
        j = bisect_left(ordered, (x, -1))
        a, i = ordered[j % h]
        return (a-x) % N >= lengths[i]

    def pair(x):
        return min(x, T*x % N)

    def eligible(x):
        return low(x) and low(T*x % N) and x % M != M-1

    L = 5*h
    P0 = 2*(L+1)+2
    for start in range(E//2, E, 2):
        base = start-start % 2
        cuts = [base+2*min(i, length) for i in range(h)]
        neg = [((2*i+1)*Z//2+cuts[i]//2) % N for i in range(length)]
        if all(T*x % N != x and eligible(x) and gap(x) == (i, cuts[i])
               for i, x in enumerate(neg)) and len(set(map(pair, neg))) == length:
            break
    else:
        raise AssertionError("no test starts")
    flagged = set(map(pair, neg))

    def children(e):
        return {v for x in (e, T*e % N) for b0 in range(P0+1)
                for d in range(P0-b0+1)
                if (v := pair((x+(b0+1)*Z+d) % N)) in flagged}

    nxt = {e: children(e) for e in flagged}
    heights = {}
    for _ in range(length):
        for e in flagged:
            if nxt[e] <= heights.keys():
                heights[e] = max((heights[v]+1 for v in nxt[e]), default=0)
    assert len(heights) == length and max(heights.values()) == length-1

    def margin(x):
        return (2*L+4)**(1+heights[pair(x)]) if pair(x) in flagged else 1

    H = (2*L+4)**(length+1)
    # N-independent arithmetic of the repair. The first term gives a
    # positive horizontal difference on every low step, including wraps.
    def U(x):
        i, a = gap(x)
        return H*(2*i*E+h*a+8*E*(a >= cuts[i]))

    def moves(x):
        if x not in sites:
            yield (x+1) % N, 0
        if eligible(x):
            yield (x+Z) % N, margin(x)

    bad = set()
    for x in range(N):
        if x not in sites:
            assert U((x+1) % N) >= U(x)
        if low(x):
            inc = U((x+Z) % N)-U(x)
            if inc < 0:
                assert inc < -margin(x)
                bad.add(x)
            else:
                assert inc >= H
    assert bad == set(neg)
    assert all((x+1) % N not in bad for x in bad)

    values = {}
    frontier = {}
    for x in neg:
        y = (x+Z) % N
        frontier[y] = U(x)-U(y)-margin(x)
    for _ in range(1, P0):
        other = {}
        for x, v in frontier.items():
            values[x] = max(values.get(x, 0), v)
            for y, step in moves(x):
                value = v+U(x)-U(y)+step
                other[y] = max(other.get(y, value), value)
        frontier = other
    assert all(v < 0 for v in frontier.values())

    def V(x):
        return U(x)+values.get(x, 0)

    for x in range(N):
        if x not in sites:
            assert V((x+1) % N) >= V(x)
        if eligible(x):
            y = T*x % N
            a, d = V((x+Z) % N)-V(x), V((y+Z) % N)-V(y)
            assert a+d >= 0
            assert a >= (margin(x) if values.get(x, 0) else -margin(x))
    return N, len(bad), sum(v > 0 for v in values.values())


if __name__ == "__main__":
    result = [check(*row) for row in ((5, 4, 3, 2), (19, 12, 2, 4),
                                     (29, 18, 2, 7), (47, 28, 2, 6))]
    print(result)
    print("indices, adverse starts, corrected samples:", *map(sum, zip(*result)))
