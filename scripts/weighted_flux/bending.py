"""Rational checks for RowBending.md. Run using Python 3.10+, without -O."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O.")

# Weighted variation constrained by the number of full rows.
a = F(1919, 5000)
b = F(1861, 1000)
W = 1+(1-2*a)*b
s = F(17321, 10000)
assert s*s > 3
budget = W*s


def size(cost):
    assert 0 <= cost <= W
    if cost <= a:
        return cost
    if cost <= W-a:
        return a+(cost-a)/(1+b)
    return cost-W+1


# At most one coordinate lies strictly inside one of the three affine pieces.
values = []
prices = [a, W-a, W]
for counts in product(*(range(int(budget/c)+1) for c in prices)):
    remainder = budget-sum(n*c for n, c in zip(counts, prices))
    if 0 <= remainder <= W:
        energy = sum(n*size(c)**2 for n, c in zip(counts, prices))+size(remainder)**2
        values.append((energy, counts))
assert max(values)[0] < F(13799, 10000)
print("Checked", len(values), "vertices. Weighted budget gives E < 1.3799.")

# The minimum of a central step density on intervals of given length is at an end.
# Check all endpoints of all linear pieces for the stated inverse.
for h in (F(0), a, 1-a, F(1)):
    cost = h+b*max(F(0), min(h, 1-a)-a)
    assert size(cost) == h

# Rational bounds for the two-stage construction.
low, high = F(264575131, 10**8), F(264575132, 10**8)
assert low**2 < 7 < high**2
A = (low-2)/3
assert 1+5*A**2 > F(12316, 10000)
q = F(4, 25)
z = F(5774, 10000)
w = F(1, 500)
assert 3*z*z > 1
assert 6*(q+w) < 1 and 2*z-q+2*w < 1
print("Checked both spatial clearances and E > 1.2316 for the limiting construction.")

# Discrete tests of every transition of the staggered rows. This verifies the
# indexing on sample grids. The small-gap construction is analytic.
def verify_grid(m, k, parity):
    # The labels below use the coordinate i=2*m*x and the integer time j.
    # The total corrections on the plateaus change monotonically to the right.
    def plateau(i, j):
        # Multiply normalized coordinates by 3000*m.
        pos, t, unit = 1500*i, 1500*j, 3000*m
        if t <= 480*m:
            if pos <= t+6*m:
                return 0, 3
            if abs(pos-1000*m) <= t+6*m:
                return 2, 1
            if abs(pos-2000*m) <= t+6*m:
                return 4, 1
            if pos >= unit-t-6*m:
                return 6, 1
            return (1 if pos < 1000*m else 3 if pos < 2000*m else 5), 0
        if pos <= t+6*m:
            return 0, 3
        if pos >= unit-t+480*m-6*m:
            return 6, 3
        return 7, 2

    last = {}
    for j in range(k+1):
        row = {i: plateau(i, j) for i in range((parity-j) % 2, 2*m+1, 2)}
        blocks = [i for i in row if row[i] != row.get(i-2)]
        assert [row[i][0] for i in blocks] == (
            list(range(7)) if F(j, 2*m) <= q else [0, 7, 6])
        for i, (x, y) in row.items():
            for t in (i-1, i+1):
                if t in last:
                    a0, h = last[t]
                    assert y > h or (y == h and x == a0)
        last = row


for m, k in [(600, 692), (701, 809)]:
    for parity in range(2):
        verify_grid(m, k, parity)
print("Checked the two parities and all adjacent row transitions on two grids.")
