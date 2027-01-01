"""Finite independent checks for RankSplice and the step-field estimate.

Integer arrays only.  No inference about a limiting optimum from the tests.
"""
from collections import Counter
from itertools import product
from random import Random


def local():
    """Try both sides of each seam on bounded integer data."""
    count = Counter()
    for left_d, right_d, left_q, right_q, d1, d2, q1, q2 in product(range(-2, 3), repeat=8):
        if d1 > d2 or q1 < q2:
            continue
        if left_d <= right_d and right_q + right_d <= q2 + d2:
            choices = right_q <= q1, left_d <= d2
            assert any(choices)
            count["lower", choices] += 1
        if left_q >= right_q and right_d + right_q >= q2 + d2:
            choices = left_q >= q2, right_d >= d1
            assert any(choices)
            count["upper", choices] += 1
    assert len(count) == 6
    print("single seams", sum(count.values()), sorted(count.values()))


def check(p, d):
    tests = 0
    for i, j in product(range(len(p)), range(len(p[0]))):
        if j:
            assert p[i][j] >= p[i][j - 1]
            tests += 1
        if i:
            assert d[i][j] >= d[i - 1][j]
            tests += 1
            if j + 1 < len(p[0]):
                assert p[i][j] - d[i][j] <= p[i-1][j+1] - d[i-1][j+1]
                tests += 1
    return tests


def array_trial(rng, L, length, count):
    a = L + 2
    b = a + length - 1
    T = b + L + 3
    p = [[0] * T]
    d = [[0] * T]
    for i in range(1, L+1):
        pi = sorted(rng.randrange(-40, 41) for _ in range(T))
        di = []
        for j in range(T):
            k = min(j+1, T-1)
            di.append(max(d[-1][j], pi[j]-p[-1][k]+d[-1][k]) + rng.randrange(4))
        p.append(pi)
        d.append(di)
    tail = max(d[-1]) + 300*(L+1)
    p.append([0]*T)
    d.append([tail]*T)
    count["tests"] += check(p, d)
    B = max(max(abs(x), abs(y), abs(x-y)) for u, v in zip(p, d) for x, y in zip(u, v))
    P = [sum(row[a:b+1]) for row in p]
    D = [sum(row[a:b+1]) for row in d]
    Q = [x-y for x, y in zip(P, D)]
    eps = rng.randint(1, 20)
    star = [D[0]+eps]
    S = 0
    for i in range(1, L+2):
        star.append(star[-1]+max(0, P[i]-P[i-1]))
        S += min(D[i]-D[i-1], Q[i-1]-Q[i])
        assert S == D[i] - star[i] + eps
        assert S >= -2*B*i
    assert S >= 2*eps
    p = [[x*length for x in u] for u in p]
    d = [[x*length for x in u] for u in d]
    newp = [u[:] for u in p]
    newd = [u[:] for u in d]
    lower, upper = a-1, b+L+1
    caps = 0
    for i in range(1, L+1):
        for j in range(lower+1, upper):
            newp[i][j] = P[i]
            newd[i][j] = star[i]
            caps += j < a or j > b
        assert lower < a <= b < upper
        if i == L:
            break
        q1, q2 = P[i]-star[i], P[i+1]-star[i+1]
        lo = p[i+1][lower]-d[i+1][lower] <= q1, d[i][lower] <= star[i+1]
        hi = p[i][upper]-d[i][upper] >= q2, d[i+1][upper-1] >= star[i]
        for choices in (lo, hi):
            assert any(choices)
            count["forced"] += not all(choices)
        lower -= rng.choice([k for k in range(2) if lo[k]])
        upper -= rng.choice([k for k in range(2) if hi[k]])
    assert caps <= 2*L*L
    count["tests"] += check(newp, newd)
    for i in range(1, L+1):
        assert sum(newp[i][a:b+1]) == sum(p[i][a:b+1])
        assert sum(newd[i][a:b+1]) == star[i]*length
    count["arrays"] += 1


def pos(u):
    return sum(max(0, y-x) for x, y in zip(u, u[1:]))


def convolution(rng):
    """Positive variation under weighted shifts and a common ordered sample."""
    for _ in range(2000):
        rows = [[rng.randint(-51, 51) for _ in range(70)] for _ in range(7)]
        weights = [rng.randint(0, 100) for _ in rows]
        cols = sorted(rng.randrange(10, 60) for _ in range(41))
        shifts = [rng.randint(-10, 10) for _ in rows]
        sample = [sum(w*u[j+k] for w, u, k in zip(weights, rows, shifts)) for j in cols]
        assert pos(sample) <= sum(w*pos(u) for w, u in zip(weights, rows))
    print("positive variations", 2000)


if __name__ == "__main__":
    local()
    rng = Random(529012)
    count = Counter()
    for size in (1, 2, 3, 7, 13, 30):
        for duration in (1, 2, 7, 10, 100):
            for _ in range(30):
                array_trial(rng, size, duration, count)
    assert count["forced"] > 0
    print("both seams", dict(count))
    convolution(rng)
