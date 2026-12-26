"""Integer checks of the steps, reflections and paired paths of DiagonalChannels.

These are finite tests. The uniform result in the note uses the margin in
the limiting geometry. No file or external package is required.
"""
from math import isqrt


def pell(index):
    q, p = 1, 1
    for _ in range(index):
        q, p = 2*q + 3*p, q + 2*p
    assert 3*p*p - q*q == 2
    return q, p


def check(index, gap):
    q, p = pell(index)
    m, h = pell(index + gap)
    M, k = 2*m, 2*h
    b = p*M - q*k
    parity = (1 + (M-k+b)//2) % 2
    assert b > 0 and b % 2 == 0 and parity == 1

    # D0 lies between lo/scale and hi/scale.
    scale = 10**18
    r = isqrt(3*scale**2)
    lo, hi = p*scale - (q*(r+1)+2)//3, p*scale - q*r//3
    assert 0 < lo < hi and (100*hi*q < 58*scale)
    assert 100*b*scale < 104*lo*M
    # The two period formulas for 2D, tabulated on one full period.
    def phase(d):
        return sum(2*((2*d-M-b+k-2*k*t)//(2*M))
                   for t in range(q)) - (2*p-2*q-p*q)

    table = [phase(d) for d in range(M)]
    for d in range(parity, M, 2):
        for t in range(q):
            assert (2*d-M-b+k-2*k*t) % (2*M)

    def twice_d(i, j):
        count = (j-h)//k
        whole, rem = divmod(i-j+count*k, M)
        return table[rem]+2*(q*whole-p*count)

    def keep(i, j):
        norm = ((i-m)*k)**2 + ((j-h)*M)**2
        lower, upper = (52*lo*M*k)**2, (52*hi*M*k)**2
        value = norm*(100*scale)**2
        assert value < lower or upper < value
        return value > upper

    sites = edges = changed = 0
    for j in range(k+1):
        for i in range((parity-j) % 2, M+1, 2):
            if not keep(i, j):
                continue
            sites += 1
            plus, minus = twice_d(i, j), twice_d(i, -j)
            assert twice_d(-i, -j) == -plus
            assert twice_d(-i, j) == -minus
            if i in (0, M):
                assert plus+minus == 4*q*(i//M)
            if j in (0, k):
                assert plus-minus == -4*p*(j//k)
            for di, dj in [(2, 0), (1, 1), (1, -1)]:
                I, J = i+di, j+dj
                if I > M or J < 0 or J > k or not keep(I, J):
                    continue
                dp = twice_d(I, J)-plus
                dn = twice_d(I, -J)-minus
                assert dp in (0, 2) and dn in (0, 2)
                if dj:
                    assert (dp if dj == 1 else dn) == 0
                    changed += int(dp+dn != 0)
                edges += 1

    # Check full segments as well, using exact integer coordinates.
    # The two starts have the same labels. Stay off horizontal mirrors
    # and enforce the common bridge away from vertical mirrors.
    def pair(i, j):
        if not 0 < i-b < i < M or not 0 < j < h:
            return False
        for sign in (1, -1):
            for t in range(q):
                offset = (i-m+h+t*k-sign*j) % M
                distance = min(offset, M-offset)
                if (distance*100*scale)**2 <= (58*hi)**2*(M*M+k*k):
                    return False
            if (i-sign*j) % 2 == 0:
                return False  # no mirror corners
        if ((h-j)*100*scale)**2 <= (58*hi*k)**2:
            return False
        assert 2*(q*k+b) == 2*p*M
        assert (j+q*k) % (2*k) == (j-q*k) % (2*k)
        return True

    mid = (M-k)//2 + 4*b//5
    pairs = sum(pair(i, j) for i in range(mid-b//10, mid+b//10+1)
                for j in range(1, 1+b//10) if (i+j) % 2 == parity)
    assert pairs > 0
    print(f"q={q:2}, M={M:4}, k={k:4}, sites={sites}, "
          f"edges={edges}, changed diagonals={changed}, path pairs={pairs}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for level in (1, 2, 3):
        check(level, 2)
