"""Record list and inclined cuts in HoleWidth. Exact integer tests."""
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O.")


def records():
    terms = [(1, 1), (2, 3)]
    for _ in range(24):
        p, q = terms[-2]
        terms.append((2*p+q, 3*p+2*q))
    # Rigorous comparison of 3p - sqrt(3) q with the last record.
    def smaller(p, q, a, b):
        x, y = p-a, q-b
        return x < 0 or 3*x*x < y*y  # y positive

    last = (1, 0)
    pos = 0
    limit = 1_000_000
    for q in range(1, limit+1):
        p = isqrt(q*q//3)+1
        if smaller(p, q, *last):
            assert (p, q) == terms[pos]
            assert 3*p*p-q*q == 2+pos % 2
            assert last[0]*q-last[1]*p == 1
            if pos > 1:
                pp, qq = terms[pos-2]
                k = 2+pos % 2
                assert (p, q) == (k*last[0]-pp, k*last[1]-qq)
            last = (p, q)
            pos += 1
    assert last[1] <= limit < terms[pos][1]
    print(f"Verified all {pos} upper records through q={limit:,}.")
    return terms


def grid(p, q, m, h):
    # Delete a disk of radius .47*Delta. No horizontal cut of length
    # Delta fits inside this disk. The normal cut fits with margin.
    M, k = 2*m, 2*h
    b = p*M-q*k
    assert 0 < 3*k*k-M*M < M and b > 0 and b % 2 == 0
    assert (50*M)**2 < 47**2*(M*M+k*k)
    parity = (1+(M-k+b)//2) % 2
    base = [2*sum((2*r-M-b+k-2*k*t)//(2*M) for t in range(q))
            - (2*p-2*q-p*q) for r in range(M)]
    for r in range(parity, M, 2):
        for t in range(q):
            assert (2*r-M-b+k-2*k*t) % (2*M) != 0

    # Twice the phase in the original cell and in reflected copies.
    def phase(i, j):
        sx, i = divmod(i, M)
        sy, j = divmod(j, k)
        w = (i-j+h) % M-m
        count = 0 if j >= h else -1
        if 2*abs(w) < b:
            sign = (M*M+k*k)*(j-h)+k*k*w
            assert sign
            count = 0 if sign > 0 else -1
        a, r = divmod(i-j+count*k, M)
        return base[r]+2*(q*(sx+a)-p*(sy+count)), count != (0 if j >= h else -1)

    old = {}
    sites = edges = changed = 0
    radius2 = (47*b*k)**2
    for j in range(k+1):
        row = {}
        for i in range((parity-j) % 2, M+1, 2):
            if 10000*((i-m)**2*k*k+(j-h)**2*M*M) <= radius2:
                continue
            a, cut1 = phase(i, j)
            c, cut2 = phase(i, -j)
            assert phase(-i, -j)[0] == -a and phase(-i, j)[0] == -c
            if i in (0, M):
                assert a+c == 4*q*(i//M)
            if j in (0, k):
                assert a-c == -4*p*(j//k)
            sites += 1
            changed += cut1 or cut2
            if i-1 in old:
                x, y = old[i-1]
                assert a == x and c-y in (0, 2)
                edges += 1
            if i+1 in old:
                x, y = old[i+1]
                assert c == y and x-a in (0, 2)
                edges += 1
            if i-2 in row:
                x, y = row[i-2]
                assert a >= x and c >= y
                edges += 1
            row[i] = a, c
        old = row
    assert changed > 0
    print(f"p/q={p}/{q}, M={M}, k={k}, sites={sites:,}, "
          f"edges={edges:,}, changed phase at {changed} sites.")


if __name__ == "__main__":
    seq = records()
    for j in (2, 3, 4):
        grid(*seq[j], 989, 571)
