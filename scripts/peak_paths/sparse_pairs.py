"""Exact prefix and signed-charge checks for the sparse paired cut lemma.

Uses synthetic slot data and the integer Pell permutations from paired_cuts.
SciPy only proposes a compression. All acceptance checks use integers.
"""
from collections import defaultdict
from random import Random

from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from paired_cuts import grid

assert __debug__


def check(b, h, exponent, seed):
    rng = Random(seed)
    M, N, E, T, Z, A, B, label, sites, low, coord = grid(b, h, exponent)
    k = N//(2*M)
    eligible = {i for i in low if (i+1) % M and i*T % N in low}
    scale = 16
    w = 8*E//3 if h == 12 else 2*E
    # Uniform small amounts on every eligible pair, then fill the slot
    # totals nearly uniformly with self-pairs. The order is tested below.
    old = [int(i in eligible) for i in range(N)]
    for j in range(h):
        row = [label(j, n) for n in range(A(j), B(j+1))]
        walls = [i for i in row if i in eligible and i*T % N == i]
        debt = (len(row)-w)*scale-sum(old[i] for i in row)
        assert walls and debt > 0
        prefix = [0]
        for i in row:
            prefix.append(prefix[-1]+scale-old[i])
        stops = [coord[i][1]-A(j) for i in walls]+[len(row)]
        # Keep the primitive in [0,w] up to both sides of each wall.
        paid = 0
        for p, i in enumerate(walls):
            goal = ((p+1)*debt)//len(walls)
            lo, hi = prefix[stops[p+1]]-w*scale, prefix[stops[p]+1]
            assert lo <= hi
            value = max(lo, min(goal, hi))
            assert paid <= value <= debt
            old[i] += value-paid
            paid = value
        assert paid == debt

    def potentials(amount):
        assert min(amount) >= 0
        assert all(v == amount[i*T % N] and (not v or i in eligible)
                   for i, v in enumerate(amount))
        cuts, increments = {}, [0]*N
        for j in range(h):
            value = 0
            for n in range(A(j), B(j+1)):
                value += scale-amount[label(j, n)]
                cuts[j, n] = value
            assert value == w*scale

        def U(j, n):
            if n < A(j):
                return 0
            if n >= B(j+1):
                return w*scale
            return cuts[j % h, n+(j//h)*E]

        for i, (j, n) in coord.items():
            increments[i] = U(j, n)-U(j-1, n)
            assert U(j, n)-U(j, n-1) == scale*int(i in low)-amount[i]
        assert sum(increments) == w*E*scale
        assert all(increments[i] == 0 for i in sites)
        for i in range(N):
            assert increments[i]-increments[i-1] == (
                scale*(int(i in low)-int((i-Z) % N in low))
                -amount[i]+amount[i-Z])
        return cuts, increments

    before, alpha = potentials(old)
    assert min(alpha) == 0, (b, exponent, min(alpha))
    fees = {}
    endpoints = defaultdict(set)
    for _ in range(2*h):
        i = rng.randrange(N)
        for offset in range(rng.randrange(2, 6)):
            v = (i+offset) % N
            fees[v] = rng.randrange(-7, 8)
            j, n = coord[v]
            for slot in (j-1, j):
                endpoints[slot % h].add(n+(slot//h)*E)
    # Pin the exact hits at a small set of marks, including translates.
    near = {i for i in eligible if any(
        abs((coord[i][1]-coord[v][1]+E//2) % E-E//2) <= k//3
        for v in list(fees)[:2])}
    fixed = {i for i in near if T*i % N in near}
    rest = eligible-fixed
    delta = max(scale, scale*E//12)
    block, total = {}, []
    for j in range(h):
        empty = True
        for n in range(A(j), B(j+1)):
            i = label(j, n)
            if n-1 in endpoints[j]:
                empty = True
            if i not in rest:
                continue
            if empty or total[-1]+old[i] > delta:
                total.append(0)
                empty = False
            block[i] = len(total)-1
            total[-1] += old[i]
    assert set(block) == rest
    # One column per orbit. Every row has integral right side. A basic
    # solution of this incidence system has at most half-integer entries.
    cols = [sorted({i, T*i % N}) for i in sorted(rest) if i <= T*i % N]
    edges = [(block[i], j) for j, pair in enumerate(cols) for i in pair]
    r, c = zip(*edges)
    matrix = coo_matrix(([1]*len(edges), (r, c)),
                        shape=(len(total), len(cols))).tocsr()
    result = linprog([rng.random() for _ in cols], A_eq=matrix, b_eq=total,
                     method="highs-ds")
    assert result.success
    # Double all product weights to check over the integers.
    new2 = [2*old[i] if i in fixed else 0 for i in range(N)]
    used = 0
    for x, pair in zip(result.x, cols):
        t = round(2*x)
        if t:
            used += 1
            for i in pair:
                new2[i] = t
    assert used <= len(total)
    got = [0]*len(total)
    for i in rest:
        got[block[i]] += new2[i]
    assert got == [2*t for t in total]
    scale *= 2
    after, beta = potentials(new2)
    assert max(abs(after[z]-2*t) for z, t in before.items()) <= 2*delta
    assert all(abs(y-2*x) <= 4*delta for x, y in zip(alpha, beta))
    assert all(beta[i] == 2*alpha[i] for i in fees)
    assert sum(f*(beta[i]-2*alpha[i]) for i, f in fees.items()) == 0
    active = sum(t > 0 for t in new2)
    assert active < len(eligible)
    return N, len(eligible), len(fixed), active, len(fees), sum(t < 0 for t in beta)


if __name__ == "__main__":
    tests = [(5, 4, 2, j) for j in range(5)]
    tests += [(19, 12, 2, 31), (5, 4, 3, 67)]
    results = [check(*args) for args in tests]
    print("tests, samples, old support, pinned, new support, fee steps, "
          "negative relaxed coefficients:", len(tests), *map(sum, zip(*results)))
