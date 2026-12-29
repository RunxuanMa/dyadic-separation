"""Integer certificate for J120-support-zh.md. Run with Python 3.9+.
The corner capacity bounds in J120-strips-zh.md are used separately.
"""
from collections import Counter
from math import isqrt, lcm
from functools import lru_cache

from check_j120_projection import trial
from check_j120_strips import R, oler

if not __debug__:
    raise RuntimeError("checks require assertions")

M = 64
N = 1024
B = lcm(25000, 29000, M, N)
Q = 10**6
scale = Q*B*8


def count(k):
    if k == 0:
        return 0
    v = 25**2+(k-2)**2
    return max(k, min(2*k-4, isqrt(v-1)+2))


def table(m):
    assert B % (m*1000) == 0
    s = B//(m*1000)
    h = R[13]*s
    a = [r*s for r in R[:13] for _ in range(4)] + [h]*6
    for k in range(1, 19):
        b = B//2-500*s*k
        assert h <= b <= B//2
        a.extend([b]*(2*(count(k)-count(k-1))))
    assert len(a) == 120
    return a


def orbit(x):
    for u in (x, B-x):
        for v in (0, B):
            yield u, v
            yield v, u


measure = Counter(q for x in table(25) for q in orbit(x))
assert sum(measure.values()) == 960


@lru_cache(None)
def low(x, y=0):
    return sum(w*isqrt(Q**2*((x-a)**2+(y-b)**2))
               for (a, b), w in measure.items())


def high(x, y=0):
    return low(x, y)+960


def margins():
    h0 = R[13]*(B//29000)
    assert 4*866**2 < 3*1000**2
    t0 = 866*(B//29000)
    s = B//M
    mixed = min(low(i+s)+low(j+s)-high(i, j)-high(h0)
                for i in range(0, B//2, s) for j in range(0, i+1, s))
    s = B//N
    normal = min(low(i+s)-high(i, t0) for i in range(0, B//2, s)
                 if i+s >= h0)
    print("scale", scale, "mixed", mixed, "normal", normal)
    assert 5*mixed > 17*scale
    assert 10*normal > 17*scale


def compare():
    energy2 = sum(low(x) for x in table(25))
    for m in (25, 29):
        u = 2*sum(high(x) for x in table(m))-energy2
        print("m", m, "upper before depth", u, "over", 2*scale)
        assert u < 5466*2*scale
    assert 5466*10-2*16*17 < 5412*10
    assert trial(25000) > 5414


if __name__ == "__main__":
    assert [count(k) for k in range(19)] == [
        0, 1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31]
    oler()
    margins()
    compare()
    print("strict separation through 1/25")
