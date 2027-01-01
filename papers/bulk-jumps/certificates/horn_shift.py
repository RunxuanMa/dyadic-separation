"""Exact small-order verification of HornShift. Only Python integers.

Use Horn's original recursive test, without a spectral solver or a hive
construction.  The test also checks the specific witnesses of sections
4 and 5, not only that the new inequalities follow.
"""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations
import sys


def total(x, indices):
    return sum(x[j] for j in indices)


def little(indices):
    return tuple(x-i for i, x in enumerate(indices))


@lru_cache(None)
def horn(n):
    # Zero-based subsets. Value s(s-1)/2 in the index sum condition.
    result = []
    for size in range(1, n):
        subsets = list(combinations(range(n), size))
        by_sum = defaultdict(list)
        for k_set in subsets:
            by_sum[sum(k_set)].append(k_set)
        smaller = horn(size)
        for i_set in subsets:
            for j_set in subsets:
                need = sum(i_set)+sum(j_set)-size*(size-1)//2
                for k_set in by_sum[need]:
                    if all(total(i_set, i)+total(j_set, j)-total(k_set, k)
                           <= len(i)*(len(i)-1)//2 for i, j, k in smaller):
                        result.append((i_set, j_set, k_set))
    return result


@lru_cache(None)
def additive(x, y, z):
    assert all(sorted(v) == list(v) for v in (x, y, z))
    assert sum(x)+sum(y) == sum(z)
    assert all(total(x, i)+total(y, j) <= total(z, k) for i, j, k in horn(len(x)))
    return True


def cycle(indices, start, length):
    if not length:
        return indices
    def step(x):
        if x == start:
            return x+length-1
        return x-1 if start < x < start+length else x
    return tuple(sorted(map(step, indices)))


def count(indices, start, length):
    return sum(start <= z < start+length for z in indices)


def bump(z, val, amt):
    a = list(z)
    a.remove(val)
    a.append(val+amt)
    return tuple(sorted(a))


def run(n):
    cnt = Counter()
    allowed = set(horn(n))
    for c in range(n):
        for d in range(n-c):
            e = n-c-d
            a = n-d
            for I, J, K in horn(n):
                p, q = count(I, 0, d), count(K, 0, c)
                margin = p+count(J, 0, c)-count(J, a, d)-q
                assert margin >= 0
                if margin:
                    continue
                assert p == count(J, a, d) and q == count(J, 0, c)
                r = len(I)
                C, D, E = c-q, d-p, e-r+p+q
                assert min(C, D, E, r-p-q) >= 0
                x, y, z = map(little, (I, J, K))
                for u in range(e+1):
                    for v in range(d+1):
                        k = u+v
                        if k == 0:
                            continue
                        i, j, h = count(I, d, u), count(J, a, v), count(K, c, k)
                        assert h <= i+j
                        if c in K:
                            assert d in I and (d == 0 or a in J)
                        elif (u and d in I) or (v and a in J):
                            cnt["strict"] += 1
                            continue
                        ii, jj, kk = cycle(I, d, u), cycle(J, a, v), cycle(K, c, k)
                        X, Y, Z = map(little, (ii, jj, kk))
                        if c in K:
                            cnt["present"] += 1
                            f, g = u-i, v-j
                            assert f <= E and g <= D and f+g <= k-h
                            assert X == bump(x, D, f)
                            assert not d or Y == bump(y, C+E, g)
                            zz = bump(z, C, f+g)
                        else:
                            cnt["absent"] += 1
                            x1 = tuple(t+(l < p) for l, t in enumerate(x))
                            y1 = tuple(t-(l >= r-p) for l, t in enumerate(y))
                            assert min(x1) >= 1 and additive(x1, y1, z)
                            y2 = tuple(t+(l < q) for l, t in enumerate(y1))
                            z2 = tuple(t+(l < q) for l, t in enumerate(z))
                            assert additive(x1, y2, z2)
                            ox = tuple(-(l < p+i) for l in range(r))
                            oy = tuple((l >= r-p+j)-(l < q) for l in range(r))
                            oz = tuple(sorted(t+s for t, s in zip(ox, reversed(oy))))
                            assert additive(ox, oy, oz)
                            assert X == tuple(t+s for t, s in zip(x1, ox))
                            assert Y == tuple(t+s for t, s in zip(y2, oy))
                            zz = tuple(t+s for t, s in zip(z2, oz))
                        assert all(0 <= t <= s for t, s in zip(zz, Z))
                        kk0 = tuple(t+l for l, t in enumerate(zz))
                        assert (ii, jj, kk0) in allowed
    print(f"N={n}  Horn triples={len(allowed)}  {dict(cnt)}")
    return cnt


if __name__ == "__main__":
    high = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    totals = Counter()
    for n in range(2, high+1):
        totals.update(run(n))
    print(f"verified {sum(totals.values())} tight tests", dict(totals))
