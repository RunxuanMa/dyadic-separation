"""Check the level-set lemma in RowLevels with exact finite slices.

The two constant extensions have a common slope zero in u and their
prescribed signs.  The check enumerates the minimum number of marked
vertices needed in blocks where the swap rule could fail.  It is not
a computation on physical equilibria or a proof for infinite paths.
"""
from itertools import product


def check(n):
    tested = marked = 0
    for seq in product(range(3), repeat=n):
        du = [0] + [b-a for a, b in zip(seq, seq[1:])] + [0]
        for sign in product((-1, 1), repeat=n+1):
            # mark every possible end of the horizontal-free interval
            # greedily only when an inversion forces a mark
            inv = [(i+1, j) for i in range(n) for j in range(i+1, n+1)
                   if (sign[i]-sign[j]) * (du[i]-du[j]) > 0]
            # For each mask require that every inversion is separated.
            masks = [0]
            for i, j in inv:
                bound = sum(1 << (a-1) for a in range(i, j+1))
                masks = list({M for m in masks
                              for M in ([m] if m & bound else
                                        [m | (1 << (a-1))
                                         for a in range(i, j+1)])})
            marked += bool(inv)
            for t in (1, 3):
                for side in (1, -1):
                    if side*(2*seq[0]-t) > 0 and side*(2*seq[-1]-t) > 0:
                        continue
                    I = [j for j, x in enumerate(seq) if side*(2*x-t)>0]
                    turns = sum(sign[j]-sign[j+1] for j in I)
                    must_pay = side*turns
                    if must_pay > 0:
                        for mask in masks:
                            assert must_pay <= 2*sum((mask >> j)&1 for j in I)
                    tested += 1
    return tested, marked


if __name__ == "__main__":
    print("threshold checks / words with required horizontal steps", check(5))
