"""Integer and rational regression for canceling balanced height choices.

The synthetic columns model signed occurrences on pairs. The choice of
which samples are eligible in a square is an input to the analytic proof.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from random import Random

assert __debug__


def null(columns, positive=False):
    """A nonnegative dependence when it is a circuit, or a free relation."""
    n = len(columns)
    pivots = {}
    for j, col in enumerate(columns):
        x = list(map(F, col))
        v = [F(i == j) for i in range(n)]
        for p, (a, t) in pivots.items():
            c = x[p]
            if c:
                x = [u-c*w for u, w in zip(x, a)]
                v = [u-c*w for u, w in zip(v, t)]
        if not any(x):
            if not positive or min(v) >= 0:
                return v
            continue
        p = next(i for i, y in enumerate(x) if y)
        pivots[p] = ([u/x[p] for u in x], [u/x[p] for u in v])
    return None


def find_cycle(cols, d):
    for n in range(1, min(d+1, len(cols))+1):
        for indices in combinations(cols, n):
            v = null(indices, positive=True)
            if v is not None:
                assert min(v) >= 0 and max(v) > 0
                assert all(sum(a*b[i] for a, b in zip(v, indices)) == 0
                           for i in range(d))
                return {b: a for a, b in zip(v, indices) if a}
    return None


def moment(cols, d):
    return [sum(a*b[i] for b, a in cols.items()) for i in range(d)]


def check(rng, d):
    cols = {}
    for _ in range(3):
        z = tuple(rng.randrange(-1, 2) for _ in range(d))
        z1 = tuple(rng.randrange(-1, 2) for _ in range(d))
        z2 = tuple(-a-b for a, b in zip(z, z1))
        for v in (z, z1, z2):
            cols[v] = cols.get(v, 0)+10**8+rng.randint(0, 32)
    large = max(sum(x*x for x in v) for v in cols)
    H = isqrt(large)+1
    before = cols.copy()
    b = moment(before, d)
    count = 0
    while (cycle := find_cycle(cols, d)) is not None:
        count += 1
        beta = min(cols[key]/mass for key, mass in cycle.items())
        for key, mass in cycle.items():
            cols[key] -= beta*mass
            if not cols[key]:
                del cols[key]
        assert moment(cols, d) == b
    assert count > 0
    assert all(0 < x <= before[key] for key, x in cols.items())
    assert sum(cols.values()) <= d*(H**d)*sum(map(abs, b))
    assert sum(cols.values()) < sum(before.values())
    # Select independent nonnegative excesses over the ordinary choices.
    # The removed submeasure has exactly zero imbalance and cannot cost
    # less than refilling each part by its own ordinary minimum.
    for _ in range(12):
        costs = {v: rng.randint(-20, 20) for v in before}
        g = {v: costs[v]-rng.randrange(4) for v in before}
        original = sum(x*costs[v] for v, x in before.items())
        change = sum((x-cols.get(v, 0))*(g[v]-costs[v]) for v, x in before.items())
        assert change <= 0
        new = sum(x*costs[v] for v, x in cols.items())
        new += sum((x-cols.get(v, 0))*g[v] for v, x in before.items())
        assert original+change == new
        assert new-sum(g[v]*x for v, x in before.items()) == sum(
            (costs[v]-g[v])*x for v, x in cols.items())
    return count


def separated_scales(rng, s):
    H = rng.randrange(2, 100)
    k = H**(s+2)+rng.randrange(1000)
    t = [H**rng.randrange(s+2)*rng.randrange(1, H) for _ in range(s)]
    t.sort()
    t[-1] += k
    j = next(i for i in range(s+1) if not any(H**i <= x < H**(i+1) for x in t))
    theta = H**(j+1)
    assert max((x*H for x in t if x < theta), default=0) < theta
    assert max(t) >= theta


if __name__ == "__main__":
    rng = Random(263113)
    counts = [check(rng, d) for d in range(1, 6) for _ in range(45)]
    for s in range(1, 51):
        for _ in range(200):
            separated_scales(rng, s)
    print("systems, cancellations, replacement costs, scale lists:",
          len(counts), sum(counts), 12*len(counts), 50*200)
