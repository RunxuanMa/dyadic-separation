"""Finite checks for ClippedTurns through PhaseTargets, integer arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def turns():
    n = 0
    for steps in product((-1, 1), repeat=9):
        positions = [0]
        for e in steps:
            positions.append(positions[-1]+e)
        for lo, hi in [(-4, 0), (-3, 1), (0, 4), (1, 5)]:
            values = [min(hi, max(lo, p)) for p in positions]
            # End correction is exactly the unsigned telescoping difference.
            plus, minus = [sum(values[i+1]-values[i] for i, q in enumerate(steps)
                               if q == s) for s in (1, -1)]
            assert plus+minus == values[-1]-values[0]
            assert abs(plus-minus) <= 2*(hi-lo)*min(steps.count(1), steps.count(-1)) + \
                abs(values[-1]-values[0])
            n += 1
        # Macroscopic path increments in {-1,-1/2,0,1/2,1}.
        positions = [0]
        for i, s in enumerate(steps):
            positions.append(positions[-1]+s*(i % 3))
        for c in (0, 2, 4, 7):
            drift = [2*i-abs(p-c) for i,p in enumerate(positions)]
            for ll in range(-2, 12):
                # Only count cells entirely within the tube.
                value = 0
                for i in range(9):
                    assert drift[i+1]-drift[i] >= 2-abs(positions[i+1]-positions[i])
                    if ll <= drift[i] and drift[i+1] <= ll+6:
                        value += 2-abs(positions[i+1]-positions[i])
                assert value <= 6
    return n


def gaps():
    count = 0
    for lengths in product(range(1, 9), repeat=4):
        # Worst cumulative bound for this multiset. Layer cake with C=3.
        mass = sum(1 for _ in lengths)
        C = max(Q(sum(b <= a for b in lengths), a) for a in lengths)
        assert Q(mass**2, 2)/C <= sum(lengths)
        count += 1
    return count


def mulunit(a, b, e=1):
    # (2a + b sqrt3)(7 +/- 4 sqrt3) = 2a' + b' sqrt3.
    return 7*a+6*e*b, 8*e*a+7*b


def norm(a, b):
    return 4*a*a-3*b*b


def arithmetic():
    count = 0
    # Approximate a sequence of test phases by one-sided candidates, checking
    # sign and separation by squares, with no rounded radical.
    for target in (Q(1), Q(3,2), Q(211, 71), Q(7)):
        candidates = []
        for k in range(1, 2000):
            a = (int(target)+isqrt(3*k*k))//2
            while (2*a-target)**2 <= 3*k*k or 2*a-target < 0:
                a += 1
            assert 2*a-target > 0 and (2*a-target)**2 > 3*k*k
            bb = -k
            N = norm(a, bb)
            assert N > 0
            D = (2*a-target)**2-3*k*k
            assert D >= Q(1, target.denominator**2)
            if target == Q(3,2):
                assert D >= Q(1,4)
            p, q = a, bb
            for _ in range(6):
                u, v = mulunit(p, q)
                assert mulunit(u, v, -1) == (p, q)
                assert norm(u, v) == N
                p, q = u, v
            assert min(p, q) > 0
            for u, v in candidates[-8:]:
                assert abs(norm(a-u, bb-v)) >= 1
            candidates.append((a, bb))
            count += 1
    return count


if __name__ == '__main__':
    print("turns", turns(), "gaps", gaps(), "grids", arithmetic())
