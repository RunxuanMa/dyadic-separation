"""Integer replay of rounding ties and binary windows in BandMinima."""

from bisect import bisect_left
from math import gcd

assert __debug__


def grid(b, h, M, k, increments):
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    p = (-pow(b, -1, h)) % h
    E = h*Z-p*N
    assert E > 100*h
    assert (T % M, T % k) == (1, k-1)
    c = Z//2-E//4
    first = [(c+i*T+offset) % N for i, offset in enumerate(increments)]
    sites = first+[N-1-x for x in first[::-1]]
    assert len(set(sites)) == h
    lengths = [Z-((v-u) % N) for u, v in zip(sites, sites[1:]+sites[:1])]
    assert min(lengths) >= 0 and sum(lengths) == E
    sites.sort()

    def count(t):
        q, r = divmod(t, N)
        return q*h+bisect_left(sites, r)

    ends = {0, N}
    for u in sites:
        for step in (0, T, Z):
            ends.add((u+1-step) % N)
    ends = sorted(ends)
    neg = 0
    high = 0
    for u, v in zip(ends, ends[1:]):
        for j in (u, v-1):
            y = count(j+Z)-count(j)-p
            x = count(j+T)-count(j)-p
            assert y in (0, 1) and x in (-1, 0, 1)
            assert y-x == int((j+T) % N in sites)
        high += y*(v-u)
        neg += (x == -1)*(v-u)
    assert high == E
    assert neg == lengths.count(0)
    return len(ends)-1, neg


def check():
    trials = signs = ties = cells = negative = 0
    parities = set()
    for b, h in ((5, 4), (19, 12), (47, 28), (61, 36), (109, 64)):
        assert gcd(b, h) == 1
        M, k = b, h
        for j in range(1, 9):
            M, k = 2*M+3*k, M+2*k
            if j < 5:
                continue
            parities.add((M % 2, k % 2))
            for slope in range(1, 10):
                for intercept in range(10):
                    for bit in (0, 1):
                        # Line (intercept+i*slope)/10. At a half integer
                        # use both opposite alternating tie conventions.
                        offsets = []
                        for i in range(h//2):
                            q, r = divmod(intercept+i*slope, 10)
                            off = q+int(r > 5 or (r == 5 and (i+bit) % 2))
                            assert abs(10*off-intercept-i*slope) <= 5
                            ties += (r == 5)
                            if offsets:
                                assert off-offsets[-1] in (0, 1)
                                signs += 1
                            offsets.append(off)
                        n, m = grid(b, h, M, k, offsets)
                        cells += n
                        negative += m
                        trials += 1
    assert parities == {(0, 1), (1, 0)}
    print("arrays, steps, rounding ties:", trials, signs, ties)
    print("window cells, negative short labels:", cells, negative)


if __name__ == "__main__":
    check()
