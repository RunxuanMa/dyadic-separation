"""Pair two strings of end cuts with disjoint reserve heights.

Integer step units. The time marks are synthetic. The conjugations,
lift, gaps, physical starts, paired amounts and order checks are exact.
"""
from collections import Counter
from fractions import Fraction as F

assert __debug__


def program(b, h, exponent):
    M, k = b, h
    for _ in range(exponent):
        M, k = 2*M+3*k, M+2*k
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    p, q = -pow(b-h, -1, h) % h, b-h
    c = (p*q+1)//h
    E = h*Z-p*N
    T = Z-1
    W, ell = 5*E//2, c*N-q*Z
    a = ell-W
    assert a > 0 and T*T % N == 1 and T*Z % N == Z

    def site(i):
        turn, j = divmod(i, h)
        s = (E*(2*j+1))//(2*h) if j < h//2 else (
            E-1-(E*(2*h-1-2*j))//(2*h))
        return turn*E+s

    # Actual site is site(i)+1/2. A height X means [X,X+1) in step units.
    def source(i, n):
        return ((2*i+1)*(Z//2)+n) % N

    def fixed_slots(X):
        assert site(-1)+1 < X and X+1 < site(0)
        end = q-1
        while site(end+1-q) < X+a:
            end += 1
        assert site(end-q)+1 < X+a and site(end+1-q) > X+1+a
        return end

    def testcut(X, cuts):
        assert len(cuts) == fixed_slots(X)
        assert cuts == sorted(cuts)
        for i, n in enumerate(cuts):
            assert -X+1 < n < W-X-2
            assert -site(i) < n < ell-site(i+1-q)-1
            s = source(i, n)
            assert (s+1) % M and (T*s+1) % M
            tally[s] += 1

    def wall(first, last, end):
        for n in range(((first+k-1)//k)*k, last, k):
            if all((source(i, n)+1) % M for i in range(end)):
                assert all(T*source(i, n) % N == source(i, n) for i in range(end))
                return n
        raise AssertionError("wall")

    tally, used = Counter(), set()
    early, late = k//3, W-k//3
    reserve = 2
    reserve_start = 7*k
    requests = left = right = 0
    for X in (k*i//60 for i in range(-8, 9)):
        end = fixed_slots(X)
        split = end//2
        assert end > reserve+1
        cuts = []
        for i in range(end):
            if i < split:
                lo, hi = -X+8, early-8
                j, total = i, split
                left += 1
            else:
                lo, hi = late+8, W-X-8
                j, total = i-split, end-split
                right += 1
            block = (hi-lo)//total
            assert block > 4
            y = reserve_start+requests
            assert y not in used and y > 5*k
            used.add(y)
            y_end = fixed_slots(y)
            assert y_end > reserve+1 and W-y < late-4*k
            # Narrower targets near the more difficult end.
            target = (E*(5+i % 3))//10
            width = E//(18+2*(X % 13))
            for n in range(lo+j*block, lo+(j+1)*block):
                s = source(i, n)
                if (s+1) % M == 0 or T*s % N == s:
                    continue
                m = (T*s-source(reserve, 0)) % N
                if target < m < target+width:
                    assert T*s % N == source(reserve, m)
                    cuts.append(n)
                    break
            else:
                raise AssertionError("missed target")
            lwall = wall(early+10, target-1, y_end)
            rwall = wall(target+width+2, W-y-10, y_end)
            donor = [lwall]*reserve+[m]+[rwall]*(y_end-1-reserve)
            assert early < min(donor)
            testcut(y, donor)
            requests += 1
        assert cuts[split-1] < early < late < cuts[split]
        testcut(X, cuts)
    assert left+right == requests == len(used)
    assert all(tally[S*T % N] == r for S, r in tally.items())
    assert sum(r for S, r in tally.items() if S*T % N != S) == 2*requests
    return left, right, sum(tally.values())


def layer_check():
    n = 0
    for B in (5, 11, 23):
        for j in range(1, 20):
            entries = [(F(1, m), (j*m*m) % B) for m in range(1, 65)]
            def E(t):
                return min([B]+[p for w, p in entries if w >= t])
            diff = sum(E(F(1, m)) for m in range(1, 64))
            integral = sum(E(F(1, m))*(1/F(1, m+1)-1/F(1, m))
                           for m in range(1, 64))
            assert diff == integral
            for w, p in entries:
                assert diff <= B/w+64*p
                n += 1
    return n


if __name__ == "__main__":
    data = [program(b, h, j) for b, h in ((19, 12), (47, 28), (61, 36))
            for j in (9, 10, 12)]
    print("grids, left, right, cuts, cost bounds:", len(data), *map(sum, zip(*data)),
          layer_check())
