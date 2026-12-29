"""Arithmetic examples for PriceCurves, using integer scalings throughout."""

from bisect import bisect_right
from itertools import product

assert __debug__


def flat():
    # x=i/m, 2m^2 y=j, ordinate in multiples of (2m^2)^(-2)
    m = 30
    tests = 0
    for i in range(m+1):
        best = -1
        argmax = set()
        n = 2*m*m
        for j in range(n+1):
            first = j*j
            second = 4*m*m*i*i+(j-n)**2-n*n
            win = min(first, second)
            if win > best:
                best = win
                argmax.clear()
            if win == best:
                argmax.add(j)
            tests += 1
        assert (best, argmax) == (i**4, {i*i})
    return tests


def thresholds():
    # g1=min(x^2,(2-x)^2), g2=x^2 on [0,2], price x.
    # For b<a<3b, after the peak at x=1 the strict trace price
    # solves a*(2-x)^2+b*x^2=a+b on the increasing right branch.
    tilts = jumps = pairs = 0
    for a, b in product(range(1, 14), repeat=2):
        m = 3*(a+b)
        values = [a*min(i, 2*m-i)**2+b*i*i for i in range(2*m+1)]
        for p in range(-12, 45):
            tilted = [v-p*i*m for i, v in enumerate(values)]
            assert max(tilted) == max(tilted[::m])
            tilts += 1
        records = []
        for i, val in enumerate(values):
            if not records or val > values[records[-1]]:
                records.append(i)
        peak = values[m]
        jump = 0
        if b < a < 3*b:
            root = 3*(3*a-b)
            assert m < root < 2*m and values[root] == peak
            assert bisect_right([values[i] for i in records], peak) == m+1
            assert records[m+1] == root+1
            jump = root-m
            jumps += 1
        elif a >= 3*b:
            assert records[-1] == m
        else:
            assert records == list(range(2*m+1))
        for i, j in product(records, repeat=2):
            if i >= j:
                continue
            continuous = j-i-(jump if i <= m < j else 0)
            assert 0 < continuous and (a+b)*continuous**2 <= 2*(values[j]-values[i])
            pairs += 1
    return tilts, jumps, pairs


def envelopes():
    # D=(t+a)^2+c on [0,m], affine price b*t+d.
    # c=0 here, so all roots at the queried pressures are integral.
    from random import Random
    rng = Random(64824)
    n_active = n_down = checks = switches = 0
    for _ in range(200):
        tables = [(rng.randrange(1, 30), rng.randrange(1, 20),
                   rng.randrange(0, 60), rng.randrange(5, 40)) for _ in range(12)]
        h = []
        top = max(a+m for a, b, d, m in tables)
        for r in range(top+1):
            h.append(min((b*max(0, r-a)+d, j) for j, (a, b, d, m)
                         in enumerate(tables) if r <= a+m))
        active = set()
        for a, b, d, m in tables:
            if d == h[a][0]:
                active.add(a)
            if d+b*m == h[a+m][0]:
                active.add(a+m)
        assert top in active
        n_active += len(active)
        for r in range(1, top):
            delta = h[r][0]-h[r-1][0]
            future = h[r+1][0]-h[r][0]
            assert min(delta, future) >= 0
            if r not in active and r-1 not in active:
                assert future*(2*r-1) <= delta*(2*r+1)
                switches += h[r][1] != h[r+1][1]
                checks += 1
            if future*(2*r-1) > delta*(2*r+1):
                n_down += 1
    return n_active, n_down, checks, switches


if __name__ == "__main__":
    print("quartic checks", flat())
    print("linear tilts, jumps, continuous comparisons", thresholds())
    print("active levels, slope rises, concavity checks, switches", envelopes())
