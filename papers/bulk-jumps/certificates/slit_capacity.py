"""Independent integer checks for SlitCapacity and the crossing test in SlitTables.

Use Python 3.10 or newer. No dependencies. The finite tests supplement the proofs.
"""
from math import isqrt


def price_grid(m, p):
    # h = p/m. Costs in a single integer unit divisible by each needed denominator.
    # An lcm is unnecessary. Use a factorial for the short grid.
    from math import factorial
    unit = 2 * m * m * p * factorial(m)
    a = m - p
    ell = unit * p * a // (m * m)
    q = unit - ell

    def small(j):
        if m * j <= p * a:
            return unit * j * j // (m * p), 0
        if j < a:
            return unit * a * j // (m * m), unit * p * (m * j - p * a) // (m * m * j)
        return unit * j * j // (m * m), 2 * unit * j * (m - j) // (m * m) - ell

    P = [small(j)[0] if j <= m // 2 else unit // 2 - small(m - j)[0]
         for j in range(m + 1)]
    L = [small(min(j, m // 2))[1] for j in range(m + 1)]
    W = [P[j] + L[-1] - L[m - j] for j in range(m + 1)]
    assert W[m] == q and P[0] == L[0] == 0
    for i in range(1, m + 1):
        assert P[i] >= P[i - 1] and L[i] >= L[i - 1]
        for j in range(i):
            assert P[i] >= P[j] + P[i - j]

    # Minimize (4) over all finite lists on this grid. Enumerate the two
    # largest steps and compute an unbounded knapsack for the remaining ones.
    E = m * m + p * p
    target = unit * E // (m * m)
    dp = [0] + [target] * E
    best = 10 * target
    for y in range(1, m + 1):
        c = y * y
        for k in range(1, E + 1):
            dp[k] = min(dp[k], W[y] + dp[max(0, k - c)])
        for x in range(y, m + 1):
            value = W[x] + P[y] + max(0, L[y] - L[m - x])
            value += dp[max(0, E - x * x - c)]
            best = min(best, value)
    # A list [1,h] is always sharp, even at nonintegral aspect parameters.
    assert best == target, (m, p)


def witnesses(k):
    # Algebraic heights are symbols 0,1,2 representing 0,h,1.
    table = [[2] * (j + 1) + [0] * (2 * k - 2 * j - 1) + [1] * (j + 1)
             for j in range(k)]
    table.append([2] * k + [2 - (j % 2) for j in range(k + 1)])
    for j, row in enumerate(table):
        assert row[0] == 2 and len(row) == 2 * k + 1
        if j:
            assert all(row[i] >= max(table[j - 1][max(0, i - 1):i + 2])
                       for i in range(len(row)))
        # Polynomial energy as coefficients of 1,h,h^2.
        coeff = [0, 0, 0]
        c = [(0, 0), (0, 1), (1, 0)]
        for r, t in zip(row, row[1:]):
            b, a = (x - y for x, y in zip(c[r], c[t]))
            coeff[0] += b * b
            coeff[1] += 2 * a * b
            coeff[2] += a * a
        assert coeff == ([1, 0, 1] if j < k else [k, -2 * k, k])
    # Bracket the smaller root h_k by rational numbers with denominator 10^12.
    den = 10 ** 12
    z = isqrt((2 * k - 1) * den**2)
    lo = k * den - z - int(z * z != (2 * k - 1) * den**2)
    hi = k * den - z
    scale = (k - 1) * den
    assert scale <= 2 * lo <= 2 * hi < 2 * scale
    def sign(p):
        return scale**2 + p**2 - k * (scale - p)**2
    assert sign(lo) <= 0 <= sign(hi)
    return (scale**2 + lo**2) * den // scale**2


def seam():
    # Tiny directed lattices, coordinates in units of one diagonal step.
    # Middle barriers taper to a narrow waist. Outside the barrier the cone
    # must pay for every change of the horizontal correction.
    count = paths = 0
    for p in range(2, 11):
        for q in range(1, p + 1):
            R = p + q
            for a in range(q + 1, R):
                for e in (0, 1):
                    def nodes(w):
                        return [x for x in range(-2 * R, 2 * R + 1)
                                if (x + w) % 2 == e and
                                (abs(w) > q or abs(x) > max(1, p - q + abs(w)))]
                    def fields(x, w):
                        if abs(w) <= q:
                            return 0, int(x >= 0)
                        t = R - abs(w)
                        return (1 if w < 0 else -1) * int(abs(x) <= t), int(x >= -t)
                    reach = {}
                    for w in range(-a, a + 1):
                        new = {}
                        for x in nodes(w):
                            J, A = fields(x, w)
                            if x - 2 in new:
                                j, b = fields(x - 2, w)
                                assert A == b or j != J
                            new[x] = {x} if w == -a else set()
                            for y in (x - 1, x + 1):
                                if y in reach:
                                    j, b = fields(y, w - 1)
                                    assert j <= J and (b == A or j < J)
                                    new[x] |= reach[y]
                        reach = new
                    for x, starts in reach.items():
                        for y in starts:
                            assert x * y > 0 and abs(x - y) <= 2 * a
                            paths += 1
                    count += 1
    return count, paths


if __name__ == "__main__":
    total = 0
    for m in (12, 20, 30, 40, 60):
        for p in range(m // 2, m):
            price_grid(m, p)
            total += 1
    print("verified price grids", total)
    for k in range(5, 101):
        e = witnesses(k)
        if k in (7, 8, 9, 12, 16, 32, 64, 100):
            print("k", k, "lower bound in trillionths", e)
    print("seam cases and reachable pairs", *seam())
