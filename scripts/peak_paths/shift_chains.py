"""Integer checks for ShiftChains.md, with no arithmetic packages."""
from itertools import product, combinations_with_replacement
from random import Random


def fee(row, n):
    return sum((a - b) ** 2 for a, b in zip((0,) + row, row + (n,))) - n ** 2


def ordered(u, v):
    return all(x <= y for x, y in zip(u, v)) and all(
        x <= y for x, y in zip(u, v[1:]))


def ends(u, v, w):
    return (w[1],) + v[1:-1] + (u[-2],)


def check_ends():
    total = same = 0
    for m, n in [(3, 5), (4, 3), (5, 2)]:
        rows = list(product(range(n + 1), repeat=m))
        for v in rows:
            left = [u for u in rows if ordered(u, v)]
            right = [w for w in rows if ordered(v, w)]
            for u, w in product(left, right):
                row = ends(u, v, w)
                assert ordered(ends((0,) * m, u, v), row)
                assert ordered(row, ends(v, w, (n,) * m))
                g = fee(row, n) - fee(v, n)
                assert g == 2 * ((w[1] - v[0]) * (w[1] + v[0] - v[1])
                                 + (v[-1] - u[-2]) * (n + v[-2] - u[-2] - v[-1]))
                assert g >= 0
                total += 1
                same += g == 0
    return total, same


def check_compress():
    rng = Random(881)
    total = inner = varied = 0
    for m in range(3, 13):
        n = 23
        for _ in range(1200):
            zero, one = (0,) * m, (n,) * m
            blocks = [[zero], [zero]]
            v = zero
            for j in range(rng.randint(2, 10)):
                rows = []
                for r in range(1 + rng.randrange(2)):
                    v = tuple(min(n, max(x, (v[i - 1] if i and not r else 0))
                                  + rng.randrange(5)) for i, x in enumerate(v))
                    rows.append(v)
                blocks.append(rows)
            blocks += [[one], [one]]
            picked = [max(rows, key=lambda v: fee(v, n)) for rows in blocks]
            changed = [zero] + [ends(*picked[j-1:j+2]) for j in range(1, len(picked)-1)] + [one]
            for j, row in enumerate(changed):
                assert not j or ordered(changed[j-1], row)
                assert all(fee(row, n) >= fee(v, n) for v in blocks[j])
                total += 1
                if m == 3 and 2 <= j < len(picked) - 2:
                    assert row == (picked[j+1][1], picked[j][1], picked[j-1][1])
                    inner += 1
                    low, high = blocks[j][0][1], blocks[j][-1][1]
                    for x in range(low, high + 1):
                        for r in (j - 1, j + 1):
                            z = list(changed[r])
                            z[0 if r < j else 2] = x
                            assert fee(tuple(z), n) >= fee(picked[r], n)
                            varied += 1
    return total, inner, varied


def check_shift():
    count = touched = 0
    n = 7
    for m in range(2, 16):
        for x0 in combinations_with_replacement(range(1, n), 5):
            x = (0,) * m + x0 + (n,) * m
            for s in range(m, m + 6):
                if x[s] <= x[s - 1]:
                    continue
                # The leading epsilon and the K_j increments, with zero
                # padding before it, in units of the new denominator.
                k = [0] * (m - 1) + [1]
                for j in range(m, s):
                    k.append(1 + 2 * n * (sum(k[1-m:]) + m))
                den = 2 * n * k[-1]
                k += [0] * (len(x) - len(k))
                y = [a * (den // n) + b for a, b in zip(x, k)]
                assert y == sorted(y)
                for t in range(m - 1, len(x)):
                    v = tuple(x[t-i] for i in range(m))
                    w = tuple(y[t-i] for i in range(m))
                    inc = fee(w, den) * n**2 - fee(v, n) * den**2
                    if t < s:
                        assert inc > 0
                    if t > s + m - 2:
                        assert inc == 0
                    if s <= t <= s + m - 2:
                        assert v[t-s] == x[s] and k[s] == 0
                        touched += 1
                count += 1
    return count, touched


if __name__ == "__main__":
    print("end replacements, equal:", check_ends())
    print("blocks, triples, adjacent comparisons:", check_compress())
    print("perturbations, incidence tests:", check_shift())
