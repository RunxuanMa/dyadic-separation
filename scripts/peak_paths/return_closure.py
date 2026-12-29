"""Synthetic return closure with separated Pell scales. No floating point."""
from itertools import islice, product
from random import Random

from packet_comparison import center
from packet_cuts import grid
from pell_comparison import seeds

assert __debug__


def close(initial, p, rng):
    # Words are read in increasing order of rank scales. The low prefix
    # controls angular differences; the high suffix controls rank differences.
    used = set(initial)
    leaves = [(-1, p)]
    witnesses = []
    first = 0
    while True:
        old_count = len(used)
        for s in rng.sample(range(p), p):
            ranks = {}
            angles = {}
            for w in sorted(used):
                if w[s] != 1:
                    ranks.setdefault(w[s+1:], {})[w[s]] = w
                    angles.setdefault(w[:s], {})[w[s]] = w
            for suff, ab in ranks.items():
                if len(ab) != 2:
                    continue
                for pref, cd in angles.items():
                    if len(cd) != 2:
                        continue
                    w = pref+(1,)+suff
                    if w in used:
                        continue
                    for a, b in list(leaves):
                        if a < s < b:
                            def classes(l, r):
                                return {u[l+1:r] for u in initial}
                            assert len(classes(a, s)) < len(classes(a, b))
                            assert len(classes(s, b)) < len(classes(a, b))
                            leaves.remove((a, b))
                            leaves.extend([(a, s), (s, b)])
                    assert all(any(w[l+1:r] == u[l+1:r] for u in initial)
                               for l, r in leaves)
                    witnesses.append((s, ab[0], ab[2], cd[0], cd[2], w))
                    used.add(w)
        if first == 0:
            first = len(used)
        if old_count == len(used):
            break
    signature = {tuple(w[l+1:r] for l, r in leaves) for w in used}
    assert len({(tuple(w[l+1:r] for l, r in leaves),
                 tuple(w[i] for i, _ in leaves if i >= 0))
                for w in used}) == len(used)
    return witnesses, len(leaves)-1, len(used)-first, len(used)-len(signature)


def units(n):
    a, b = 1, 0
    for _ in range(n):
        a, b = 2*a+3*b, a+2*b
    return a, b


def test(b, h, p, rng):
    # Take powers 8 apart and a grid much longer than the largest rank.
    D = 3*h*h-b*b
    M, k, N, _, Z, _, _ = grid(b, h, 8*(p+3))
    ranks = [D*units(8*(j+1))[1] for j in range(p+1)]
    assert ranks[-1] < k
    shifts = [center(Z*t, N) for t in ranks]
    for r, eps in zip(ranks, shifts):
        assert eps < 0 and D*N < -4*r*eps < 2*D*N
    words = list(product(range(3), repeat=p))
    sums = {w: sum(a*t for a, t in zip(w, ranks)) for w in words}
    positions = {w: Z*t % N for w, t in sums.items()}
    for w in words:
        assert center(positions[w], N) == sum(a*t for a, t in zip(w, shifts))
    stats = [0]*5
    for _ in range(12):
        initial = rng.sample(words, len(words)//5)
        new, cuts, later, aliases = close(initial, p, rng)
        stats[0] += cuts
        stats[1] += later
        stats[2] += aliases
        for s, A, B, C, D0, P in new:
            j = sums[B]-sums[A]
            d = sums[P]-sums[A]
            assert 0 < d < j and ranks[s] < j < 3*ranks[s]
            assert (positions[A]+j*Z-positions[B]) % N == 0
            assert (positions[A]+d*Z-positions[P]) % N == 0
            v = center(positions[C]-positions[D0], N)
            t = center(positions[C]-positions[P], N)
            assert 0 < t < v and D*N//2 < j*v < 2*D*N
            assert 0 < j < ranks[-1] and v*ranks[-1] > N
            stats[3] += 1

            # A return of order r and error of order 1/r: equality on
            # adjacent open ranges alone cannot decide this comparison.
            diff = ranks[s]
            eps = center(Z*diff, N)
            assert abs(eps)*diff <= D*N and abs(eps)*ranks[s+1] > D*N
            stats[4] += 1
    return stats


if __name__ == "__main__":
    rng = Random(111)
    data = [test(b, h, p, rng) for b, h in islice(seeds(), 4)
            for p in [4, 5, 6]]
    sums = list(map(sum, zip(*data)))
    assert min(sums) > 0
    print("grids, splits, later insertions, leaf ambiguities, returns, boundary examples:",
          len(data), *sums)
