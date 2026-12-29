"""Exact checks for FlowTightness, WallExcursion and VerticalRelay.

The arrays below test the level-set extension with a cut at a vertical wall.
They need not be realizable by unit contacts. No optimizer is sampled.
"""
from fractions import Fraction as Q
from itertools import product


def bounds():
    h = Q("0.52")
    price = 1 - h * (1 - h)
    energy = 1 + h * h
    assert price == Q(".7504") and energy == Q("1.2704")
    assert 3 * (Q(".575") + Q(".002")) ** 2 < 1  # 2H for R <= .001
    slope_bound = Q(".51") * (price - Q(".575") * energy)
    assert slope_bound > 0 and slope_bound**2 < 3 * Q(".006")**2
    cap = Q("1.01")
    multiplier = Q("1.17")
    penalty = Q(".41")
    for e in map(Q, ("1.28", "1.31")):
        assert Q(1, 16) < e - cap**2 < cap**2
        assert 0 < (multiplier * e - cap)**2 < e - cap**2
        assert 0 < (multiplier * e - penalty)**2 < e
    forcing = multiplier * (1 - Q("1.31") * Q(".51") / 6)
    assert forcing > Q("1.03") > 1 + 4 * Q(".002")
    # Counting just one step does not work when the cap is dropped.
    steps = (Q("1.13"), Q(".125"))
    e = sum(d * d for d in steps)
    assert Q("1.29130") < e < Q("1.29600")
    assert sum(d * min(1, 4*d) for d in steps) < multiplier * e
    return slope_bound, forcing, e


def test_cut(n, side):
    # q,p nonnegative, q-p is twice the horizontal coordinate.
    axis = range(n)
    sites = [(q, p) for q in axis for p in axis if side * (q-p) >= 0]
    # Adjacent comparison pairs with the same q and with the same p.
    diagonal = [(a, b) for a in sites for b in sites
                if (b[0]-a[0], b[1]-a[1]) in ((0, 1), (1, 0))]
    row = [(a, b) for a in sites for b in sites
           if (b[0]-a[0], b[1]-a[1]) == (1, -1)]

    def families(index):
        # Within each column points come in increasing order of j=q+p.
        columns = [[a for a in sites if a[index] == i] for i in axis]
        for starts in product(*(range(len(c)+1) for c in columns)):
            values = {}
            grid = {}
            for i, c in enumerate(columns):
                for k, a in enumerate(c):
                    values[a] = int(k >= starts[i])
                # Constant padding on missing tails, before and after.
                for j in range(2*n-1):
                    if j < sum(c[0]):
                        grid[i, j] = 0
                    elif j > sum(c[-1]):
                        grid[i, j] = 1
                    else:
                        grid[i, j] = values[c[j - sum(c[0])]]
            yield values, grid

    def test(grid, i, k, j):
        if i <= k:
            return min(grid[a, j] for a in range(i, k+1))
        return max(grid[a, j] for a in range(k, i+1))

    valid = 0
    for (qv, qg), (pv, pg) in product(families(0), families(1)):
        can_mark = [z for z in sites if qv[z] == pv[z]]
        high = [z for z in can_mark if qv[z]]
        low = [z for z in can_mark if not qv[z]]
        for bits in product((0, 1), repeat=len(high)):
            marked = [z for z, bit in zip(high, bits) if bit]
            # Mark ALL compatible low sites. They give zero to the max.
            zeros = [z for z in low if not any(
                a <= z[0] and b <= z[1] for a, b in marked)]
            W = {(q, p): max([0] + [
                min(test(qg, q, a, q+p), test(pg, p, b, q+p))
                for a, b in marked]) for q, p in sites}
            assert all(W[z] == 1 for z in marked)
            assert all(W[z] == 0 for z in zeros)
            assert all(W[a] <= W[b] for a, b in diagonal)
            for a, b in row:
                assert W[b]-W[a] <= max(0, qv[b]-qv[a])
                assert W[a]-W[b] <= max(0, pv[a]-pv[b])
            valid += 2**len(zeros)
    return valid


if __name__ == "__main__":
    print("sqrt(3) times wall bound, forcing before O(D), cap test energy:",
          *bounds())
    for domain in (1, -1, 0):
        print("side", domain, "input pairs with compatible marks:",
              test_cut(3, domain))
