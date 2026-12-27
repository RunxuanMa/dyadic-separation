"""Integer sample checks of the two-site construction in TwoLimits section 5.

Use direct circular mass windows and recompute the localized correction
on every nonbinary row. The proof for growing grid size is analytic.
"""
from bisect import bisect_left
from fractions import Fraction as F
from math import gcd, lcm

assert __debug__


def tails(R):
    U = {0: F(1, 4), -R-1: F(0), -R-2: F(0)}
    for j in range(0, -R, -1):
        U[j-1] = U[j]**2/16
    V = {j: 2*U[j-1] for j in range(-R-1, 1)}
    U[1] = V[1] = F(1)
    one = lcm(*(x.denominator for x in U.values()))
    return one, {j: (int(U[j]*one), int(V[j]*one)) for j in V}


def run(M, k, b, h, R):
    assert gcd(M, k) == 1 and 3*k*k-M*M == 3*h*h-b*b
    q, r, N = b-h, h//2, 2*M*k
    p = (-pow(q, -1, h)) % h
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    assert T*T % N == 1 and T*Z % N == Z
    E = h*Z-p*N
    assert E > 0
    one, tab = tails(R)
    # Close placement for h=4 uses two equal coordinates to test the
    # right trace. For larger orders use the blocks of Theorem 1.
    split = 2 if h == 4 else (r+1)//2
    x = {}
    m = (Z-366*E//1000)//2
    step = 4*R+12
    for j in range(-R-1, 1):
        for i in (0, 1):
            x[(m+i*T+j) % N] = tab[j+1][i]-tab[j][i]
    for i in range(2, r):
        c = (m+i*T-(i-1)*step if i < split
             else (Z-634*E//1000)//2+i*T-(i-split)*step)
        x[c % N] = one
    for j, v in list(x.items()):
        x[N-1-j] = v
    assert sum(x.values()) == h*one and min(x.values()) >= 0

    labels = sorted(x)
    weights = [0]
    for i in labels:
        weights.append(weights[-1]+x[i])

    def cum(j):
        a, i = divmod(j, N)
        return a*weights[-1]+weights[bisect_left(labels, i)]

    def H(j):
        return cum(j+T)-cum(j)-one*p

    def Y(j):
        return cum(j+Z)-cum(j)-one*p

    # All pieces of both windows, including the cut itself.
    cuts = {(j+1-l) % N for j in labels for l in (0, T, Z)}
    rows = set()
    psi = {}
    for j in range(-R, 1):
        u, v = tab[j]
        row = [u, v-u, one-v]
        pp = [y*(one-y) for y in row]
        neg = -sum(min(0, a) for a in pp)
        pos = sum(max(0, a) for a in pp)
        assert neg > pos > 0
        c = (T*m+j*T) % N
        total = F(0)
        for a, i, want in zip(pp, (-1, 0, 1), row):
            index = (m+j+i*T) % N
            assert H(index) == want and (T*index-c-i) % N == 0
            rows.update([index, (-index-T) % N])
            bval = F(a*(pos+neg), 2*(neg if a < 0 else pos))
            assert (a == bval == 0) or a < bval
            total += bval
            if i < 1:
                I = (c+i+1) % N
                assert I not in psi and -I % N not in psi
                psi[I] = total
                psi[-I % N] = -total
        assert total == 0
    checks = cuts | rows | {(i+1) % N for i in rows}
    assert all(Y(i) >= 0 for i in checks)
    assert all(H(i) in (0, one) or i in rows for i in checks)
    assert len(rows) == 6*(R+1)
    for i, v in psi.items():
        if v > 0:
            assert Y(T*i) > 0
        if v < 0:
            assert Y(T*(i-Z)) > 0
    return len(checks), len(rows)


if __name__ == "__main__":
    grids = cuts = entries = 0
    for b, h in [(5, 4), (19, 12), (29, 18), (33, 20), (61, 36), (67, 40)]:
        M, k = b, h
        for j in range(1, 8):
            M, k = 2*M+3*k, M+2*k
            if j >= 4:
                for R in [3, 5, 7]:
                    n, t = run(M, k, b, h, R)
                    grids += 1
                    cuts += n
                    entries += t
    print("grid/tail pairs", grids, "cut checks", cuts, "row entries", entries)
