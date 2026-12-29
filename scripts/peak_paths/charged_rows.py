"""Exact finite regressions for ChargedRows."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random

assert __debug__


def check_stagger():
    total = assignments = missed = forbidden = charged = 0
    # Slots 0,...,p-1. Each mark is propagated into the available slots.
    for p in range(2, 6):
        for R, m in product((1, 2), (1, 2, 3)):
            for r in range(-R, p+R-1):
                occupied = {i for i in range(p) if -R < i-r <= R}
                assert occupied
                times = (-2, p+m+1)
                cases = tuple(range(-p-2, p+2*m+2))
                for cuts in combinations_with_replacement(cases, p-1):
                    total += 1
                    n = {-1: -p-4, p-1: p+2*m+4}
                    n.update(enumerate(cuts))
                    if any(-R <= i-r <= R and
                           any(a-i-1 <= n[i] < a-i+m for a in times)
                           for i in range(p-1)):
                        forbidden += 1
                        continue
                    prev = -1
                    for a in times:
                        direct = {i: 0 for i in occupied}
                        ordinary = dict(direct)
                        for l in range(-1, m):
                            v = a+l
                            pay = [i for i in occupied if n[i-1] <= v-i < n[i]]
                            hits = [i for i in range(p) if n[i-1]+i-1 < v < n[i]+i]
                            if not hits:
                                i, = [i for i in range(p-1) if v == n[i]+i]
                                assert i not in occupied and i+1 not in occupied
                                missed += 1
                            else:
                                i, = hits
                            assert i >= prev
                            prev = i
                            assert pay == ([i] if i in occupied else [])
                            for j in pay:
                                direct[j] += 1
                                charged += 1
                            if i in occupied:
                                ordinary[i] += 1
                            assignments += 1
                        assert ordinary == direct
    assert missed and forbidden and charged
    return total, assignments, charged, missed, forbidden


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def taylor():
    rng = Random(829)
    count = zero = 0
    for dim in range(1, 7):
        for r in range(1, 101):
            u = [F(rng.randint(1, 99), 100) for _ in range(dim)]
            v = [F(rng.randint(0, 10), 10) for _ in range(dim)]
            inc = [y-x for x, y in zip(u, v, strict=True)]
            grad = [F(0)]*dim
            curvature = delta = F(0)
            for _ in range(15):
                m = F(rng.randint(0, 5), 2**rng.randint(0, 20))
                zero += not m
                a = [rng.randint(-3, 3) for _ in u]
                b = F(rng.randint(-5, 5), 7)
                value, new = dot(a, u)+b, dot(a, v)+b
                curvature += m*dot(a, inc)**2
                delta += m*(new*new-value*value)
                for i in range(dim):
                    grad[i] += 2*m*value*a[i]
            # Dual of the box for maximizing this gradient.
            work = sum(max(F(0), g) for g in grad)-dot(grad, u)
            at_v = sum(max(F(0), g) for g in grad)-dot(grad, v)
            assert work >= 0 and at_v >= 0
            assert curvature == delta+at_v-work
            count += 1
    return count, zero


if __name__ == "__main__":
    print("cuts, assignments, charges, empty ties, excluded", *check_stagger())
    print("weighted identities, vanishing weights", *taylor())
