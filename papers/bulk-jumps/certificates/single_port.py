"""Rational breakpoint audit for SinglePort and SeparatedBands."""
from fractions import Fraction as Q
from itertools import combinations

# An affine function is stored as (intercept, slope).
def value(f, z):
    return f[0] + f[1] * z

def breaks(lines):
    for (c, a), (d, b) in combinations(lines, 2):
        if a != b:
            yield (d - c) / (a - b)

limit = Q(12, 100)
cut = Q(14, 100)
zero = Q(0)
pieces = [(zero, Q(2)), (cut, zero), (Q(8, 45), -Q(2, 5))]
points = {zero, limit, *breaks(pieces)}
for c, a in pieces:
    # Include intersections with both formulas even on inactive pieces.
    points.update(breaks([(Q(-1), Q(4)), ((c - 2) / 3, (1 + a) / 3)]))

left, right = Q(53, 57), Q(7, 171)
assert left - Q(8, 9) == right
assert 7 * cut < 1 and 5 * limit + 2 * cut <= Q(88, 100)
assert Q(4, 7) + 3 * limit > left and Q(4, 7) - 4 * limit > right
body, feedback = {}, {}
for z in sorted(points):
    if not zero <= z <= limit:
        continue
    w = min(value(piece, z) for piece in pieces)
    assert z <= w <= min(cut, 2 * z)
    assert w - z >= min(z, Q(1, 1000))
    d = min(-1 + 4*z, (-2 + z + w)/3)
    body[z] = d - w - 2*z
    feedback[z] = d + 4*w
    assert body[z] <= -left and feedback[z] <= -right
    print(z, w, body[z], feedback[z])
for costs, expected in [(body, -left), (feedback, -right)]:
    assert max(costs.values()) == expected
    assert costs[Q(53, 513)] == expected

# Counting chains by cumulative force. The discarded separating rows
# each carry at most 1 unit. Each open interval retains >= 1 unit.
def group(weights):
    kept = []
    running, first = 0, 0
    for i, w in enumerate(weights):
        assert 0 <= w <= 1
        if running >= 1:
            kept.append((first, i, running))
            first, running = i+1, 0
        else:
            running += w
    assert all(1 <= m < 2 for _, _, m in kept)
    assert sum(weights) <= 3 * len(kept) + 2
    return kept

if __name__ == "__main__":
    from random import Random
    rng = Random(2971)
    for n in range(160):
        for alphabet in [(0, 1), (0, 1, 2, 99, 100), tuple(range(101))]:
            group([Q(rng.choice(alphabet), max(alphabet)) for _ in range(n)])
    print("Exact single-port exponents and separated-chain counting checks passed.")
