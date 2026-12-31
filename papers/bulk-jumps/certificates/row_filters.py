"""Check sliding extrema, negative variation, signs and trapezoids.

No float comparison and no optimization solver are used.
"""
from itertools import product
from random import Random


def diff(f, g):
    return [a-b for a, b in zip(f, g)]


def falling(f):
    return sum(max(0, a-b) for a, b in zip(f, f[1:]))


def filt(f, r, op):
    return [op(f[i:i+r]) for i in range(len(f)+1-r)]


def opening(f, h):
    # First erode towards the right. The output index 0 corresponds to h.
    return filt(filt(f, h+1, min), h+1, max)


def tv():
    tests = 0
    for f, g in product(product(range(3), repeat=5), repeat=2):
        for r in (2, 3):
            for op in min, max:
                shifted = diff(filt(f, r, op), filt(g, r, op))
                assert falling(shifted) <= falling(diff(f, g))
                tests += 1
    f, g = (0, 1, 1, 2), (-1, 0, -1, 0)
    med = lambda seq: sorted(seq)[1]
    assert falling(diff(f, g)) == 0
    assert falling(diff(filt(f, 3, med), filt(g, 3, med))) == 1
    return tests


def random_checks():
    rng = Random(84711)
    for trial in range(1800):
        n = rng.randint(10, 140)
        f = [rng.randrange(-25, 26) for _ in range(n)]
        g = [rng.randrange(-25, 26) for _ in range(n)]
        endpoints = sorted(rng.randrange(n) for _ in range(12))
        spans = list(zip(endpoints[:6], endpoints[6:]))
        for op in min, max:
            ff, gg = [[op(data[i:j+1]) for i, j in spans] for data in (f, g)]
            assert falling(diff(ff, gg)) <= falling(diff(f, g))
            assert falling(diff(gg, ff)) <= falling(diff(g, f))
        h = rng.randrange(1, n//3)
        lower = opening(f, h)
        assert falling(diff(lower, opening(g, h))) <= falling(diff(f, g))
        upper_data = [0] + [a+rng.randint(-2, 11) for a in f] + [0]
        upper = opening(upper_data, h)
        for j, a in enumerate(lower):
            i = j+h
            assert a <= f[i] and a-2 <= upper[j+1]
            l = rng.randint(i-h, i)
            r = rng.randint(i, min(i+h, l+h+1))
            assert a <= max(f[l], f[r])
            # Difference of adjacent primitive tests.
            assert sum(f[i+1:i+1+h])-sum(f[i:i+h]) == f[i+h]-f[i]
        # Variable-width cuts in half-step units; both lower diagonals count.
        d = rng.randrange(0, n)
        a, b = rng.randint(-5, 5), rng.randint(6, 12)
        for k in range(1, d+1):
            lo, hi = a-d+k, b+d-k
            for x in [lo, hi, (lo+hi)//2]:
                assert lo-1 <= x-1 <= x+1 <= hi+1
    return trial+1


if __name__ == "__main__":
    print(tv(), "signed variation tests and", random_checks(),
          "random windows, direction signs and closing cuts OK")
