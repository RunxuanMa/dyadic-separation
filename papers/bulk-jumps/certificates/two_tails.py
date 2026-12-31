"""Exact tests of the two one-sided energy inequalities and the residual factors."""
from fractions import Fraction as F
from itertools import product
import random


def factor(n):
    return (1 << (n//2)) * (F(3, 2) if n % 2 else 1)


def tight(n):
    # Solve the symmetric equality recursion with a unit tail on each side.
    half = [1 << i for i in range(n//2)]
    return [1] + half + ([1 << (n//2)] if n % 2 else []) + half[::-1] + [1]


def test_list(a):
    total, low = sum(a), 0
    penalty = 0
    for p in a[1:-1]:
        low += 1
        s = min(sum(a[:low]), sum(a[low+1:]))
        penalty = max(penalty, p-s)
    c = factor(len(a)-2)
    assert total <= c*(a[0]+a[-1])+2*(c-1)*penalty
    return total == c*(a[0]+a[-1])+2*(c-1)*penalty


def port():
    count = 0
    # v at the last high point bounded by both upper projections.
    for u, upper, c, incoming, outgoing, height, slack in product(
            range(-4, 5), range(6), range(6), (-1, 1), (-1, 1),
            range(5), range(3)):
        high = 11-abs(upper-u)-slack
        low = high-height
        val = 11+outgoing*(upper-c)-low-incoming*(u-c)
        assert val >= height-2*abs(upper-c)
        count += 1
    return count


if __name__ == "__main__":
    rng = random.Random(811)
    for n in range(1, 90):
        a = tight(n)
        assert test_list(a)
        # With penalty one one may remove both exterior units.
        a[0] = a[-1] = 0
        assert test_list(a)
        for _ in range(50):
            test_list([rng.randrange(100) for i in range(n+2)])
    small = 0
    for length in range(3, 9):
        for a in product(range(4), repeat=length):
            test_list(a)
            small += 1
    print("port checks", port(), "small lists", small, "extremal sizes 1..89 OK")
