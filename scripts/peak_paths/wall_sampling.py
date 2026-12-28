"""Exact arithmetic checks for the wall samples in WallSampling.

Each narrow test interval has two candidate walls. One is chosen to
fail in one of the slots. The translated interval must work too.
No extremality or price assertion is tested by this finite regression.
"""

from math import gcd

assert __debug__


def check(b, h, exponent):
    assert gcd(b, h) == 1 and h % 4 == 0 and b > h
    assert (h+1)**2*3 > (b+3)**2 and 3*(h+2)**2 < (b+6)**2
    p = -pow(b-h, -1, h) % h
    M, k = b, h
    for _ in range(exponent):
        M, k = 2*M+3*k, M+2*k
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T, E = Z-1, h*Z-p*N
    assert E > 0 and E % k == 0 and T*T % N == 1 and T*Z % N == Z
    labels = range(-4*h, 4*h+1)
    tested = lifted = 0
    for origin in (0, N//2):
        def starts(d, turn):
            for i in labels:
                I = origin+Z//2+(i-h*turn)*Z+(d*k+turn*E)
                assert T*I % N == I % N
                assert I % k == 0 and I % M == (2*i+1+d*k) % M
                assert (I+Z)*T % N == (I+Z) % N
                yield I % N

        for forbidden in labels[::max(h//8, 1)]:
            d0 = (-2*(forbidden+1)*pow(k, -1, M)) % M
            for sign in (-1, 1):
                # Two consecutive candidates at d0 and d0+sign.
                low = min(d0, d0+sign)*k-k//2
                high = low+2*k+k//4
                assert low+3*h < min(d0, d0+sign)*k
                assert max(d0, d0+sign)*k < high-3*h
                bad, good = (list(starts(d, 0)) for d in [d0, d0+sign])
                assert sum(I % M == M-1 for I in bad) == 1
                assert all(I % M != M-1 for I in good)
                assert all((j-i) % N == Z for i, j in zip(good, good[1:]))
                tested += 1
                for turn in (-2, -1, 1, 2):
                    assert list(starts(d0+sign, turn)) == good
                    lifted += len(good)
    return tested, lifted


if __name__ == "__main__":
    trials = [check(b, h, j)
              for b, h in [(19, 12), (33, 20), (47, 28), (53, 32),
                           (67, 40), (109, 64), (157, 92)]
              for j in (5, 6, 9)]
    print(len(trials), "grids,", sum(t[0] for t in trials), "pairs,",
          sum(t[1] for t in trials), "lift comparisons")
