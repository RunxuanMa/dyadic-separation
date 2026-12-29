"""Exact regressions for papers/paths/PairSteps.md. Standard library only."""
from fractions import Fraction
from itertools import combinations_with_replacement as rising, product
from random import Random


def fee(v, w, n):
    """Row fee times n**2 when the denominator is n."""
    return v * v - v * w + w * w - n * w


def check_box():
    count = 0
    n = 51
    for a, w, b in rising(range(n + 1), 3):
        for v in range(b + 1):
            delta = fee(b, a, n) - fee(v, w, n)
            assert delta == (b - v) * (b + v - w) + (w - a) * (n + b - a - w)
            assert delta >= 0
            if b > a:
                assert (delta == 0) == (v == b and w == a)
            count += 1
    return count


def check_stairs():
    # All low, or blocks of length two with one high followed by one low.
    n = 4
    total = sharp = two = loose = 0
    for widths in product([1, 2], repeat=3):
        length = sum(widths) - 1
        laws = [row + (n,) for row in rising(range(n + 1), length)]
        ends = [sum(widths[:i + 1]) - 1 for i in range(len(widths))]
        for v, w in product(laws, repeat=2):
            if any(v[i] > w[i + 1] for i in ends[:-1]):
                continue
            total += 1
            x = [0] + [max(v[i], w[i]) for i in ends]
            first = [b for b, width in zip(x[1:], widths) for _ in range(width)]
            second = [a for a, width in zip(x, widths) for _ in range(width)]
            assert all(first[i] == second[i + 1] for i in ends[:-1])
            for i, (l, r) in enumerate(zip(v, w)):
                assert l <= first[i] and second[i] <= r <= first[i]
                assert fee(l, r, n) == fee(n - r, n - l, n)
                assert fee(l, r, n) <= fee(first[i], second[i], n)
            used = True
            for i, width in enumerate(widths):
                if x[i] == x[i + 1]:
                    continue
                fees = [fee(v[ends[i] - j], w[ends[i] - j], n) for j in range(width)]
                if max(fees) < fee(x[i + 1], x[i], n):
                    used = False
            if not used:
                continue
            sharp += 1
            for width, j in zip(widths, ends):
                assert v[j] == first[j] and w[j + 1 - width] == second[j]
                if width == 2:
                    assert v[j - 1] == first[j] or w[j] == second[j]
            # First column of high, LocalRows (4) at zero tolerance.
            if any(v[j] - v[j - 1] > max(0, w[j - 1] - 2 * v[j - 1])
                   for width, j in zip(widths, ends) if width == 2):
                continue
            assert list(v) == first
            change = sum(v) + sum(w) - sum(first) - sum(second)
            assert 0 <= change <= sum(x[i + 1] - x[i] for i in range(3)
                                      if widths[i] == 2) <= n
            two += 1
            loose += change > 0
    return total, sharp, two, loose


def check_prefix():
    count = 0
    n = 7
    for digits in rising(range(1, n), 5):
        for t in range(1, len(digits) + 2):
            old = [Fraction(0)] + [Fraction(x, n) for x in digits] + [Fraction(1)]
            if old[t] <= old[t - 1]:
                continue
            multipliers = [1]
            for i in range(1, t):
                a, b = old[i - 1:i + 1]
                multipliers.append(1 + int((1 + b - 2 * a) * multipliers[-1] / (2 * b - a))
                                   + multipliers[-1])
            eps = (old[t] - old[t - 1]) / (2 * multipliers[-1])
            new = [old[j] + eps * multipliers[j] for j in range(t)] + old[t:]
            assert new == sorted(new)
            for i in range(1, len(old)):
                change = fee(new[i], new[i - 1], 1) - fee(old[i], old[i - 1], 1)
                assert (change > 0 if i < t else change < 0 if i == t else change == 0)
            b = new[0]
            for _ in range(6):
                a = b * b / 8
                assert fee(b, a, 1) > 0
                b = a
            count += 1
    return count


def check_signed():
    # All assignments at an artificial level, including ties in path times.
    rng = Random(781213)
    count = paths = 0
    for length in range(1, 7):
        for width in range(1, 6):
            cuts = list(rising(range(length), width))
            for _ in range(7):
                weights = [[rng.randrange(-11, 19) for _ in range(width)]
                           for _ in range(length)]
                minimum = min(sum(weights[i][j] for j, i in enumerate(cut))
                              for cut in cuts)
                for path in rising(range(width), length):
                    paths += 1
                    extra = [rng.randrange(1, 8) for _ in range(length)]
                    modified = [row.copy() for row in weights]
                    for i, j in enumerate(path):
                        modified[i][j] += extra[i]
                    for cut in cuts:
                        assert any(cut[j] == i for i, j in enumerate(path))
                        value = sum(modified[i][j] for j, i in enumerate(cut))
                        assert value >= minimum + min(extra)
                        count += 1
    return paths, count


if __name__ == "__main__":
    print("row boxes:", check_box())
    print("pairs, equality per step, local, remaining correction:", check_stairs())
    print("prefix perturbations:", check_prefix())
    print("signed paths, assignments:", check_signed())
