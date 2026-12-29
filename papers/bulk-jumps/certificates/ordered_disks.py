"""Finite checks for OrderedDisks. Length unit in the recurrence is 3."""
from fractions import Fraction as Q
from itertools import product


def recursion():
    # Change the speed from 10 to 1, use the same speed in both tests.
    # The discrete maxima represent the continuous problem on integer data.
    xs = range(14)
    speed, length = 1, 3
    choices = ((), ((0, 1),), ((13, 2),), ((2, 1), (9, 1)), ((7, 2),))
    count = 0
    for events in product(choices, repeat=5):
        g = [0]*len(xs)
        for values in events:
            prev = g
            w = dict(values)
            free = [max(prev[u] for u in xs if abs(u-v) <= speed)
                    + length*w.get(v, 0) for v in xs]
            g = [max(free[v]-abs(x-v) for v in xs) for x in xs]
            assert all(abs(a-b) <= 1 for a, b in zip(g, g[1:]))
            assert all(g[x] >= prev[y]+length*w.get(x, 0)
                       for x in xs for y in xs if abs(x-y) <= speed)
        best_weight = best_gain = 0
        for seq in product(*(row+(None,) for row in events)):
            selected = [(t, xw[0], xw[1]) for t, xw in enumerate(seq) if xw]
            cost = sum(max(0, abs(x-y)-speed*(b-a))
                       for (a, x, _), (b, y, _) in zip(selected, selected[1:]))
            weight = sum(v[2] for v in selected)
            if cost <= length*weight:
                best_weight = max(best_weight, weight)
            best_gain = max(best_gain, length*weight-cost)
        assert max(g) == best_gain <= length*best_weight
        count += 1
    print("event lists", count)


def recovered_steps():
    # Error in a table difference is at most 1. Reflect so b>=0.
    count = 0
    for a in range(-19, 20):
        for b in range(a, 20):
            for cap in range(1, 7):
                v = min(cap, max(-cap, b))-min(cap, max(-cap, a))
                rem = b-a-v
                assert min(rem, v) >= 0
                for w in (min(0, v-1), max(0, v+1)):
                    u = w+rem
                    assert 2*(b-a)*u >= u*u-4
                    count += 1
    print("recovered endpoint checks", count)


def exponents():
    R, B, L, D, T, N = map(Q, (".75", ".255", ".38", ".10", "-.245", ".64"))
    Z = -Q(2, 3)+Q(".005")
    A, chain = Q("-.5"), Q(".15")
    for k in (Q(-1), A):
        amp = k/2 + chain
        costs = [A+Z, Z+T-D, Z+N-1, Z+N+k, amp+Z,
                 R+k-2*L, 2*amp-R, amp+2*B+Z-R, 2*amp+B-R,
                 R-2*Q(".885")]
        for rho in (L+2*A, D+A-L):
            costs.extend((Z+Q(".26")+rho, -Q(".26")+rho+D+T))
        assert max(costs)-k < Q("-.006")
        print("worst ratio exponent at", k, max(costs)-k)
    assert 500*Q("-.002")+A < -1-Q(".002")


if __name__ == "__main__":
    exponents()
    recursion()
    recovered_steps()
