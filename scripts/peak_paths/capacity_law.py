"""Integer checks for the packing spectrum and candidate population counts.

The cutoff computation is exact on the orbit spectrum. The dyadic shells
sample the explicit leading-order strip, not a packing or a jump oracle.
"""
from collections import Counter
from math import isqrt

from frontier import sign

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def reduce_orbits(h):
    # D > 0 has -k < M <= k. For D < 0 take 0 <= k with 2*k < M,
    # so (M+sqrt(3)*k)/sqrt(-D) is in [1, 2+sqrt(3)).
    bound = 16*(h+1)  # strict upper bound on |D|
    count = {}
    for k in range(isqrt(bound)+1):
        for M in range(1-k, 2*isqrt(bound)+2):
            if not ((k and M <= k) or 2*k < M):
                continue
            D = 3*k*k-M*M
            if D == 0 or abs(D) >= bound:
                continue
            beta2 = 1+(M % 2 == k % 2 == 0)
            z = 4 if D > 0 else 2
            p = 0
            while sign(-abs(D), z*(2*h+beta2-2*p)) > 0:
                p += 1
            if p:
                count[M, k] = D, p
    return count


def fundamental(h):
    # Independent fundamental sector sqrt(|D|) <= M+s*k < (2+s)*sqrt(|D|).
    # The coordinate bound follows by adding and subtracting conjugates.
    bound = 16*(h+1)
    result = Counter()
    for k in range(2*isqrt(bound)+4):
        for M in range(3*isqrt(bound)+4):
            D = 3*k*k-M*M
            if D == 0 or abs(D) >= bound:
                continue
            if sign(M*M+3*k*k-7*abs(D), 2*M*k-4*abs(D)) >= 0:
                continue
            for p in range(h+1):
                l = (2*h+1+(M % 2 == k % 2 == 0)-2*p)
                if l > 0 and D*D < (48 if D > 0 else 12)*l*l:
                    result[D] += 1
    return result


def cutoff(h):
    rows = reduce_orbits(h)
    counts = Counter()
    for D, qty in rows.values():
        counts[D] += qty
    assert counts == fundamental(h)
    if h == 0:
        assert counts == Counter([-4, -1, 2, 3, 8, 12])
    if h == 3:
        assert sum(counts.values()) == 67
        for D in (11, 23, 39, 47):
            assert counts[D] >= 1
    print("h", h, "orbits", len(rows), "population lists", sum(counts.values()))
    if h in (0, 3):
        print("by signed norm", sorted(counts.items()))
    return sum(counts.values())


def shell(X, H):
    # Count all strips with alpha*k^2 in (X, 2X], vacancy p >= 0
    # and k times (positive error/2 or negative error/4) + p <= H.
    def end(t):
        return isqrt(isqrt((2*t)**2//3))

    lo, hi = end(X), end(2*X)
    step = {}
    for k in range(lo+1, hi+1):
        b = isqrt(3*k*k)
        for M, den in ((b, 4), (b+1, 2)):
            def ok(p):
                d = den*(H-p)
                if M == b:
                    return (d+k*M)**2 >= 3*k**4
                return d >= k*M or (k*M-d)**2 <= 3*k**4

            if not ok(0):
                continue
            i, j = 0, H+1
            while j > i+1:
                mid = (i+j)//2
                if ok(mid):
                    i = mid
                else:
                    j = mid
            assert k not in step
            step[k] = (M == b, i+1)
    length = [v for low, v in step.values()]
    first = sum(v for low, v in step.values() if low)
    assert max(length) <= H
    print("X", X, "H", H, "strips", len(length), "integer count", sum(length),
          "negative Delta", first)
    return sum(length)


if __name__ == "__main__":
    for cutoff_level in (0, 1, 2, 3, 10, 100):
        cutoff(cutoff_level)
    for e in (6, 8, 10, 12):
        shell(10**e, 10**(e//4))
    count = shell(10**12, 10000)
    assert 103*10**6 < count < 105*10**6
