"""Finite consistency checks for WallSaturation, integer arithmetic only.

Normalize individual horizontal force by alpha. Vertical force through
each gap is M. Its rightward share is a_k, its leftward share M-a_k.
For an interior row the force increment equals a_in-a_out.
The wall short-row test relaxes these increments to the whole interval
[0,M]. Long rows have arbitrary wall support. The attachment test
allows simultaneous changes of all individual amplitudes and forces.
These relaxations test necessary inequalities only.
"""
from itertools import product
from random import Random


def variation(row):
    return sum(abs(a - b) for a, b in zip(row, row[1:]))


def wall():
    tested = tight = 0
    for k in range(1, 4):
        for short in product(range(-2, 2), repeat=k):
            for long in product(range(3), repeat=k - 1):
                u = [0]
                for i, x in enumerate(short):
                    u.extend([x, long[i] if i + 1 < k else 0])
                # Coefficient 2 = sqrt(3)/alpha.
                h = variation(u)
                for M in range(1, 4):
                    for f in product(range(M + 1), repeat=k):
                        # Drop nonpositive work from long rows.
                        T = -2 * sum(x * y for x, y in zip(short, f))
                        assert T <= M * h
                        tested += 1
                        if T == M * h and h > 0:
                            tight += 1
                            assert not any(long)
                            assert all(x <= 0 for x in short)
                            assert all(x == 0 or y == M
                                       for x, y in zip(short, f))
                            assert h == -2 * sum(short)
    return tested, tight


def step():
    tested = tight = off = 0
    for k in range(1, 4):
        for b in product(range(1, 4), repeat=k):
            h0 = 2 * sum(b)
            for d in product(*(range(x + 1) for x in b)):
                # It suffices to maximize the first k-1 loads; the
                # final one can be any distinguished load by symmetry.
                for head in range(4):
                    for atom in range(4):
                        if head + atom == 0:
                            continue
                        C = head + atom
                        for last in range(C + 1):
                            T = 2 * (C * sum(d[:-1]) + last * d[-1])
                            for h in range(2 * sum(d), h0 + 1):
                                tested += 1
                                if T < h0 * head + h * atom:
                                    continue
                                if head:
                                    tight += 1
                                    assert h == h0 and d == b and last == C
                                elif h != h0:
                                    off += 1
    assert off  # can't omit positive starting mass in the argument
    return tested, tight, off


def paths():
    rng = Random(773012)
    tested = exact = 0
    for _ in range(1200):
        n, width = rng.randrange(4, 19), 36
        # A periodic row has width sites. u is constant along the
        # row. Construct v by the actual two slant inequalities.
        u = [0] + [rng.randrange(-3, 4) for _ in range(n - 1)] + [0]
        v = [[0] * width]
        for r in range(1, n + 1):
            a = v[-1]
            d = u[r] - u[r - 1]
            v.append([max(a[i] - d, a[(i+1) % width] + d)
                      + (rng.randrange(4) if rng.random() < .12 else 0)
                      for i in range(width)])
        v[-1] = [max(v[-1])] * width
        for j in range(1, n):
            table = sorted({0, n, *(rng.sample(range(1, n),
                                               rng.randrange(n)))})
            S = v[-1][0] - variation([u[i] for i in table])
            assert S >= 0
            a = v[j]
            assert max(a) - min(a) <= S
            tested += 1
            exact += (max(a) - min(a) == S and S > 0)
    assert exact
    return tested, exact


if __name__ == "__main__":
    print("wall checks, positive equalities", *wall())
    print("extension checks, equalities, zero-head exceptions", *step())
    print("row checks, positive equalities", *paths())
