"""Finite regressions for §§3 and 5 of LimitProfiles, using integers only."""

from itertools import combinations_with_replacement, product


def check_cells():
    # One lift. Use units 1/4 of a grid step. Odd heights avoid ties.
    # Each bit denotes a packet vertex, all others are free.
    # Charge a fee between consecutive packet vertices when both are present.
    tests = types = intervals = 0
    n = 7
    for mask in range(1 << n):
        packet = {j for j in range(n) if mask >> j & 1}
        cells = []
        for j in range(n):
            if j not in packet and j - 1 not in packet and cells:
                cells[-1].append(j)
            else:
                cells.append([j])
        labels = {j: i for i, cell in enumerate(cells) for j in cell}
        fees = [j for j in packet if j + 1 in packet]
        critical = {4*j+2 for cell in cells
                    for j in (cell[0]-1, cell[0], cell[-1]-1, cell[-1])}

        def allowed(i, j):
            # Include varying low slots, exemptions and ineligible fixed samples.
            if j in packet:
                return (i+2*j+mask) % 7 != 0
            return (3*i+labels[j]+mask) % 5 != 0

        def record(cuts, x, w):
            charge = tuple((j, sum(c <= j for c in cuts)) for j in fees
                           if -x < 4*j+2 < w-x)
            return tuple(labels[c] for c in cuts), charge

        # The two ends can pass one another's cells, or land in the same cell.
        for w in (2, 4, 10, 18, 30):
            breaks = sorted({-c for c in critical} | {w-c for c in critical})
            for size in (0, 1, 2, 3):
                all_cuts = list(combinations_with_replacement(range(n), size))
                possible = [cuts for cuts in all_cuts
                            if all(allowed(i, j) for i, j in enumerate(cuts))]
                seen = {}
                for x in range(-4*n-1, 6, 2):
                    lo = (-x-2)//4+1
                    hi = (w-x-2)//4+1
                    actual = {record(cuts, x, w) for cuts in possible
                              if not cuts or (lo <= cuts[0] and cuts[-1] <= hi)}
                    ids = [i for i, c in enumerate(cells)
                           if lo <= c[-1] and c[0] <= hi]
                    compressed = set()
                    for order in combinations_with_replacement(ids, size):
                        cuts = tuple(max(lo, cells[i][0]) for i in order)
                        if all(allowed(i, j) for i, j in enumerate(cuts)):
                            compressed.add(record(cuts, x, w))
                    assert actual == compressed
                    interval = sum(c < x for c in breaks)
                    assert seen.setdefault(interval, compressed) == compressed
                    tests += 1
                    types += len(actual)
                intervals += len(seen)
    print(f"cells: {tests} tests, {intervals} intervals, {types} types")


def check_edges():
    # Independent projection test of (5). Each short slot has up to two units.
    # Enumerate distributions of the units, and compare with every Hall test.
    tests = feasible = 0
    for graph in range(1 << 6):
        neighbors = [{j for j in range(2) if graph >> (2*i+j) & 1}
                     for i in range(3)]
        unions = [(subset, set().union(*(neighbors[i] for i in subset)))
                  for bits in range(1, 8)
                  for subset in [[i for i in range(3) if bits >> i & 1]]]
        for supply in product(range(3), repeat=3):
            choices = [neighbors[i] for i, s in enumerate(supply) for _ in range(s)]
            used = {(a.count(0), a.count(1)) for a in product(*choices)}
            for caps in product(range(7), repeat=2):
                exact = any(a <= caps[0] and b <= caps[1] for a, b in used)
                hall = all(sum(supply[i] for i in subset) <= sum(caps[j] for j in targets)
                           for subset, targets in unions)
                assert exact == hall
                tests += 1
                feasible += int(hall)
    print(f"edges: {tests} tests, {feasible} feasible")


if __name__ == "__main__":
    check_cells()
    check_edges()
