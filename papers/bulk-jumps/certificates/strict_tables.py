"""Small exact checks of repeated insertion, with and without fixed left edge."""
from fractions import Fraction as F
from itertools import product


def check(P):
    for row in P:
        assert all(0 <= x <= 1 for x in row)
    for row, later in zip(P, P[1:]):
        for i, x in enumerate(later):
            assert x >= max(row[max(0, i - 1):i + 2])


def energy(row):
    return sum((x - y) ** 2 for x, y in zip(row, row[1:]))


def insert(P, B, i):
    check(P)
    N, w = len(P), len(P[0]) - 1
    e = min(map(energy, P))
    r = F(w, N)
    assert 0 < e <= r
    delta = 1 - P[-B - 1][i]
    assert delta > 0
    L = (N - 1) // B
    b = [F(0)] * L + [F(1, 4)]
    for l in range(L, 1, -1):
        b[l - 1] = min(b[l] / 4, (delta * b[l]) ** 2 / (8 * r))
    gain = min(2 * delta ** 2 * (x - y) ** 2 - 2 * r * x
               for x, y in zip(b, b[1:]))
    assert gain > 0
    result = []
    for j, row in enumerate(P[:-B]):
        q, d = divmod(j, B)
        old = row[:i] + [row[i]] * (4 * B + 1) + row[i + 1:]
        new = [x + (1 - x) * b[q + (abs(k - i - 2 * B) <= d)]
               for k, x in enumerate(old)]
        assert len(new) == w + 4 * B + 1
        assert energy(new) == ((1 - b[q]) ** 2 * energy(row)
                               + 2 * ((1 - row[i]) * (b[q + 1] - b[q])) ** 2)
        assert energy(new) >= e + gain
        if row[0] == 1:
            assert new[0] == 1
        result.append(new)
    check(result)


def test():
    trials = 0
    for B, N in [(1, 5), (2, 9), (3, 14), (4, 15)]:
        for sign in product([0, 1], repeat=3):
            # A cyclic mixture of different endpoint directions.
            P = [[F(j + int(i % 2 == sign[j % 3]), N)
                  for i in range(6)] for j in range(N)]
            for i in range(len(P[0])):
                insert(P, B, i)
                trials += 1
        # Exact waves, including a level that equals 1.
        P = [[F(1)] * (j + 1) + [F(0)] * (2 * N - 2 * j - 1)
             + [F(3, 5)] * (j + 1) for j in range(N)]
        for i in [N - B, N, 2 * N]:
            insert(P, B, i)
            trials += 1
    print(trials, "exact insertions passed")


if __name__ == "__main__":
    test()
