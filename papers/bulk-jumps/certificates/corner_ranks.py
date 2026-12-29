"""Finite checks of the two rank arguments. No stress or limit is simulated."""
from itertools import product

# Vertices have integer (P,Q) up to a fixed translation.
STEPS = ((0, 1), (1, 0), (-1, 1), (1, -1))


def check_record(path, coordinate):
    """Compare the record construction to an independent first-hit search."""
    low = path[-1][coordinate]
    if low > 0:
        return
    parts = []
    start = 0
    for level in range(-1, low - 1, -1):
        i = next(i for i, v in enumerate(path) if v[coordinate] == level)
        assert path[i - 1][1 - coordinate] + 1 == path[i][1 - coordinate]
        parts.append((start, i - 1))
        start = i
    parts.append((start, len(path) - 1))
    total = 0
    for left, right in parts:
        assert left <= right and path[left][coordinate] == path[right][coordinate]
        length = path[right][1 - coordinate] - path[left][1 - coordinate]
        assert length >= 0
        total += length
    assert total == sum(path[-1])


def check_words():
    checked, exits = 0, 0
    for size in range(9):
        for word in product(STEPS, repeat=size):
            checked += 1
            p = q = 0
            path = [(p, q)]
            for dp, dq in word:
                p, q = p + dp, q + dq
                path.append((p, q))
            for k in range(2):
                check_record(path, k)
            if p > 0 and q > 0:
                assert (0 + p, q + 0) == path[-1]  # right-up then left-up
            # Check each possible last vertex of a bottom row. The first
            # increase must be caught within the number of horizontal steps.
            for index, (dp, dq) in enumerate(word):
                if dp + dq != 1:
                    continue
                start = path[index][0]
                hits = [i for i in range(index, size) if word[i][0] > 0]
                if not hits:
                    assert p <= start
                    continue
                first = hits[0]
                exits += 1
                lost = start - path[first][0]
                assert 0 <= lost <= sum(a + b == 0 for a, b in word[index:first])
                assert path[first + 1][0] == start - lost + 1
                bottom = sum(path[index])
                assert sum(path[first + 1]) > bottom
                if sum(path[first]) == bottom:
                    assert first == index and word[first] == (1, 0)
    return checked, exits


def check_cuts():
    # In the reference lattice N dot edge = alpha * Delta P. Along the
    # bottom, even the diagonals adjacent to both sides must be checked.
    edges = targets = 0
    moves = STEPS + ((0, -1), (-1, 0))
    for cutoff, bottom, height, left in product(range(-3, 4), range(-2, 3),
                                               range(1, 9), range(-9, 3)):
        top = bottom + height
        for j in range(bottom + 1, top + 1):
            for p in range(cutoff, (j - left) // 2 + 1):
                i = j - 2 * p
                for dp, dq in moves:
                    dj, di = dp + dq, dq - dp
                    assert dj - di == 2 * dp
                    if p + dp >= cutoff and j + dj <= top and j + dj > bottom and i + di >= left:
                        continue
                    edges += 1
                    if p + dp < cutoff:
                        assert dp == -1
                        targets += 1
                    if j + dj <= bottom:
                        assert dp <= 0
                        if di == 1:  # reversed left-up edge from bottom
                            assert dp == -1
                    if dp > 0:
                        assert i + di < left or j + dj > top
    return edges, targets


if __name__ == "__main__":
    print("words, first increases:", check_words())
    print("boundary edges, rank exits:", check_cuts())
