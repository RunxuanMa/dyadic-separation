"""Integer checks for OppositeFlows.md. No floating point comparisons."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import isqrt
from random import Random

from saturated_cuts import eligible

assert __debug__


def radical_test(costs, u, v):
    """Cancel identical radicals. Remaining comparisons use outward bounds."""
    left = Counter(costs)
    right = Counter((u, v, max(u, v)))
    scale = 10**15
    def value(n, up):
        a = isqrt(n*scale**2)
        return a+int(up and a*a < n*scale**2)
    lhs = sum(value(n, False)*t for n, t in (left-right).items())
    rhs = sum(value(n, True)*t for n, t in (right-left).items())
    assert lhs >= rhs, (costs, u, v)


def pairs():
    # Paths including the case of two single opposite edges.
    checks = 0
    for a, b in combinations_with_replacement(range(2, 25), 2):
        for i, j in product((0, 1), repeat=2):
            p, q = (a-1+i)//2, (b-1+j)//2
            common = a-int(a == b and p != q)
            for x, y in product(range(1, 8), repeat=2):
                costs = [x+y]*common+[x]*(a-common)+[y]*(b-common)
                radical_test(costs, p*x+q*y, (a-1-p)*x+(b-1-q)*y)
                checks += 1
    return checks


def dags():
    # Arbitrary directed acyclic bipartite graphs. Use both directions.
    rng = Random(2381)
    count = 0
    for _ in range(15000):
        n = rng.randint(2, 16)
        side = [rng.randrange(2) for _ in range(n)]
        incoming, outgoing, totals = [0]*n, [0]*n, [0, 0]
        for i in range(n):
            for j in range(i+1, n):
                if side[i] == side[j]:
                    continue
                a = rng.randrange(5)
                totals[side[i]] += a
                outgoing[i] += a
                incoming[j] += a
        radical_test([max(i, j) for i, j in zip(incoming, outgoing)], *totals)
        count += 1
    return count


def intervals():
    count = paired = 0
    for h in range(2, 50):
        for d in range(1, h//2+1):
            for length in range(1, h+1):
                a = set(range(length))
                b = {(i+d) % h for i in range(length)}
                j = max(0, d+length-h)
                paired_slots = []
                for i in range(j):
                    assert 0 <= i < i+d < length
                    assert d <= i+d < i+h < d+length
                    paired_slots.extend((i, i+d))
                u = set(paired_slots)
                assert len(u) == 2*j and u <= (a & b)
                assert len(a | b)+j == length+min(d, length)
                paired += j
                count += 1
    return count, paired


def margins():
    count = 0
    for h, q in eligible():
        if 40*(q-2) < 29*h:
            continue
        m = h//4
        # The three possible intervals in the two-orientation comparison.
        for length, d in ((q-2, 2*m), (q-2+m, m), (h, q-2-2*m)):
            j = length+d-h
            assert 0 < j <= d <= h//2
            assert 3*h*h < 2*(length+d)**2
            assert 8*(10*(h+j)-h) >= 90*h
            count += 1
    # Constants for passing from rows to distinct columns.
    assert 8_000_000*(32_000_000-4*16*160_000) > 2*32_000_000*16*160_000
    return count


if __name__ == "__main__":
    print(pairs(), "two-path checks,", dags(), "weighted DAGs")
    print(*intervals(), "circular interval pairs and disjoint slot pairs")
    print(margins(), "Pell comparisons")
