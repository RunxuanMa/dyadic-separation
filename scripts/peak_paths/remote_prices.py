"""Signed cut heights and exact primal-dual checks for RemotePrices.

Synthetic tables use integer lengths and lift period M. SciPy only finds
candidate primal and dual witnesses. Every accepted witness is verified
over the rationals. Run without Python optimization.
"""

from fractions import Fraction as F
from random import Random

import numpy as np
from scipy.optimize import linprog

assert __debug__


def solve(objective, constraints):
    """All variables free. Each row is (sparse coefficients, upper bound)."""
    names = sorted(set(objective).union(*(a.keys() for a, _ in constraints)))
    index = {v: i for i, v in enumerate(names)}
    mat = np.zeros((len(constraints), len(names)))
    for i, (a, _) in enumerate(constraints):
        for v, x in a.items():
            mat[i, index[v]] = float(x)
    c = np.array([float(objective.get(v, 0)) for v in names])
    rhs = [float(b) for _, b in constraints]
    found = linprog(c, A_ub=mat, b_ub=rhs, bounds=(None, None), method="highs")
    assert found.success

    def rational(x):
        return F(float(x)).limit_denominator(100000)

    primal = dict(zip(names, map(rational, found.x)))
    dual = list(map(rational, found.ineqlin.marginals))
    assert len(primal) == len(names) and len(dual) == len(constraints)
    for a, b in constraints:
        assert sum(x*primal[v] for v, x in a.items()) <= b
    check = {v: F(0) for v in names}
    lower = F(0)
    for y, (a, b) in zip(dual, constraints):
        assert y <= 0
        lower += y*b
        for v, x in a.items():
            check[v] += x*y
    assert all(check[v] == objective.get(v, 0) for v in names)
    assert lower == sum(x*primal[v] for v, x in objective.items())
    return lower


def check(M, S, q, ell, J, prices, rows):
    h = len(S)
    assert 0 < q < h and 0 < J < ell

    def site(i):
        return S[i % h] + M*(i//h)

    def left(i):
        return -site(i)

    def right(i):
        return ell-site(i-q)

    assert all(left(i) < t < right(i) and t % M in prices for i, t in rows)
    assert not set(prices) & {end(i) % M for end in (left, right) for i in range(h)}

    def weight(i, t):
        return rows.get((i % h, t+M*(i//h)), 0)

    def p(x):
        return max(i for i in range(-h, (x//M+2)*h) if site(i) <= x)

    def D(w):
        # Mid-cell x+1/2. Each state is the next integral time to charge.
        total = 0
        for x in range(M):
            state = {-x: 0}
            last = w-x
            for i in range(p(x)+1, p(x+ell-w)+q+1):
                best, nxt = None, {}
                for t in range(-x, last+1):
                    if t in state:
                        best = state[t] if best is None else min(state[t], best)
                    nxt[t] = best
                    best += weight(i, t)
                state = nxt
            total += state[last]
        return total

    heights = [D(w) for w in range(J+1)]
    assert heights[0] == 0
    assert all(a+c >= 2*b for a, b, c in zip(heights, heights[1:], heights[2:]))
    if heights[-1] <= 0:
        return None

    s = ("s",)
    conditions = []
    I = {}
    cost = {s: 20}

    def add(a, b, m=1):
        out = a.copy()
        for v, x in b.items():
            out[v] = out.get(v, 0)+m*x
        return {v: x for v, x in out.items() if x}

    def B(i, t, sign=0):
        assert left(i) <= t < right(i)
        if sign:
            assert left(i) < t and t % M in prices
        return {("B", i % h, t+M*(i//h), sign): 1, s: i//h}

    def diff(a, b):
        return add(a, b, -1)

    for i in range(h):
        for t in range(left(i), right(i)):
            if t < right(i+1):
                V = diff(B(i+1, t), B(i, t))
                conditions.append(({v: -x for v, x in V.items()}, 0))
                I = add(I, V)
            if t == left(i):
                continue
            if t % M not in prices:
                conditions.append((diff(B(i, t-1), B(i, t)), 0))
                continue
            g = diff(B(i, t, -1), B(i, t, 1))
            conditions.extend(((diff(B(i, t-1), B(i, t, -1)), 0),
                               (g, weight(i, t)),
                               (diff(B(i, t, 1), B(i, t)), 0)))
            cost = add(cost, g, -prices[t % M])
            if t < right(i+1):
                for sign in (-1, 1):
                    conditions.append((diff(B(i, t, sign), B(i+1, t, sign)), 0))

    answers = []
    for d in (F(heights[-1]), F(heights[-1], 2)):
        bounds = conditions+[(add(I, {s: -J}), -d)]
        slope = max((d-heights[w])/(J-w) for w in range(J))
        assert solve({s: 1}, bounds) == slope
        price = solve(cost, bounds)
        loose = 20*slope-sum(prices[t % M]*f for (_, t), f in rows.items())
        assert price >= loose
        answers.append((slope, price, loose))
    return heights, answers


def main():
    rng = Random(22981)
    M = 8
    count = strict = signed = 0
    for trial in range(150):
        h = rng.randrange(3, 7)
        q = rng.randrange(1, h)
        S = sorted([0]+[rng.choice((0, 4, 8)) for _ in range(h-1)])
        ell, J = 16, rng.randrange(10, 16)
        prices = {1: 1, 3: 2, 6: 3}
        rows = {}
        for i in range(h):
            a = -S[i]
            b = ell-S[(i-q) % h]-M*((i-q)//h)
            for t in range(a+1, b):
                if t % M in prices:
                    rows[i, t] = rng.choice((0, 0, 1, 1, 2, 3, -1))
        result = check(M, S, q, ell, J, prices, rows)
        if result is None:
            continue
        heights, answers = result
        strict += answers[0][1] > answers[0][2]
        signed += min(rows.values()) < 0
        count += 1
    assert strict > 10 and signed > 10 and count > 20
    print("positive tables, strict improvements at full height, signed:",
          count, strict, signed)
    print("rational primal-dual checks:", 4*count)


if __name__ == "__main__":
    main()
