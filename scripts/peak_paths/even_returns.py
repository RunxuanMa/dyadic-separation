"""Integer regression checks for EvenReturns and ThinPressure.

The cut tests use every interval on several finite grids. The theorem for
arbitrary grids, and the path inequality of unbounded order, are analytic.
"""
from bisect import bisect_left
from fractions import Fraction as F
from math import gcd

assert __debug__


def bounds():
    lo, hi = F(173205, 100000), F(173206, 100000)
    assert lo*lo < 3 < hi*hi
    # Upper bounds at the endpoints chosen in EvenReturns section 5.
    d, D = 2-hi, 2-lo
    c = F(34, 100)
    x = F(1, 10)
    assert 4*d-1-4*(x+2*D)+3-c*((x+2*D)**2-x*x) > F(12, 100)
    assert 4*D-1-4*x+c*((x+1-2*d)**2-x*x) < -F(12, 100)
    x = F(32, 100)
    assert d < x+4*d-1 < x+4*D-1 < 2*d
    assert (8*d-2-4*(2*x+6*D-1)+5
            - c*((x+4*D-1)**2-x*x)) > F(12, 100)
    b, h = 4, 3
    for _ in range(9):
        assert (b, h) != (3, 1)
        b, h = (7*b+12*h) % 17, (4*b+7*h) % 17
    assert (b, h) == (4, 3)


def check(M, k, b, h):
    r, q = h//2, b-h
    p = (-pow(q, -1, h)) % h
    c = (1+p*q)//h
    assert h % 2 == 0 and q % 2 == 1 and r < q <= h-3
    assert gcd(M, k) == 1 and 3*k*k-M*M == 3*h*h-b*b
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    E, L = h*Z-p*N, c*N-q*Z
    assert E > 0 and 27*E < 10*L < 28*E
    assert T*T % N == 1 and T*Z % N == Z
    # x near 1/20. x*E is an odd integer.
    start = Z//2-E//40
    for t in range(start, start+500*h):
        angle = (2*T*t+1-(2*r+1)*Z) % (2*N)
        if 4*E <= 5*angle <= 5*E:
            break
    else:
        raise AssertionError("angle not found")
    s = Z-2*t+1
    assert 4*E < 100*s < 6*E
    lengths = [0]*h
    lengths[r-1], lengths[-1] = E-s, s
    x = [(t-1+i*Z) % N for i in range(r)]
    x += [N-1-m for m in x[::-1]]
    for i in range(h):
        assert (x[i]+Z-x[(i+1) % h]) % N == lengths[i]
    labels = sorted(x)
    assert len(set(x)) == h
    down = {(t+i*Z) % N for i in range(r-1)}
    down |= {(-T-j) % N for j in down}
    assert len(down) == h-2
    nu = {}
    for i in range((q+1)//2):
        j = (T*t+i*Z) % N
        nu[j] = nu[N-1-j] = 1 if i == q//2 else 2
    assert len(nu) == q+1 and sum(nu.values()) == 2*q
    assert not set(x).intersection(nu)
    assert all(T*j % N in down for j in nu)
    # Direct and reflected arguments, twice their coordinate in grid units.
    for i in range((q+1)//2):
        j = (T*t+i*Z) % N
        assert (2*j+1-(2*(r+i)+1)*Z) % (2*N) == angle
        assert (-2*j-1-(2*(r+q-1-i)+1)*Z) % (2*N) == 2*(L-E)-angle

    def label(i, step):
        i %= N
        return (bisect_left(labels, (i+step) % N)
                - bisect_left(labels, i)+(i+step >= N)*h-p)

    ends = {0, N}
    for m in set(x).union(nu, down):
        for shift in (0, T, Z):
            ends.add((m-shift) % N)
            ends.add((m+1-shift) % N)
    ends = sorted(ends)
    cells = []
    for a, b1 in zip(ends, ends[1:]):
        ht, hz = label(a, T), label(a, Z)
        assert ht in (-1, 0, 1) and hz in (0, 1)
        assert (ht == -1) == (a in down)
        assert hz-ht == ((a+T) % N in labels)
        assert ht == label(-a-T, T) and hz == label(-a-Z, Z)
        cells.append((a, b1, hz))
    assert sum((v-u)*w for u, v, w in cells) == E
    # The primitive is multiplied by 2E, and phi(t)-phi(-t) by 2E.
    nd = sorted(nu)
    prefix = [0]
    for m in nd:
        prefix.append(prefix[-1]+nu[m])

    def cumulative(i):
        turns, loc = divmod(i, N)
        return turns*prefix[-1]+prefix[bisect_left(nd, loc)]

    order = {m: i for i, m in enumerate(x)}
    for W, eta in ((1, 0), (0, 1)):
        beta = W+h*eta
        V = [0]
        for i, l in enumerate(lengths):
            V.append(V[-1]+2*E*(W*(i == r-1)+eta)-2*beta*l)
        assert V.pop() == 0

        def value(i):
            m = labels[bisect_left(labels, i % N)-1]
            u = (i-m) % N or N
            count = cumulative(m+u)-cumulative(m+1)
            return V[order[m]]+beta*(2*u-1)-W*E*count

        def odd(i):
            return value(i)-value(-i)

        integrated = 0
        for a, b1, hz in cells:
            dz = odd(a+Z)-odd(a)
            assert dz == odd(b1-1+Z)-odd(b1-1)
            if hz == 0:
                assert dz >= 4*E*eta
                integrated += (b1-a)*dz
            if a not in order:
                assert odd(a+1)-odd(a) == 4*beta-2*E*W*nu.get(a, 0)
        assert integrated == 4*E*(W*(L-E+s)+eta*(N-E))
    return len(cells)


if __name__ == "__main__":
    bounds()
    grids = total = 0
    for b, h in ((47, 28), (61, 36), (109, 64), (203, 118), (889, 514)):
        assert gcd(b, h) == 1
        M, k = b, h
        for j in range(1, 13):
            M, k = 2*M+3*k, M+2*k
            if j >= 7:
                total += check(M, k, b, h)
                grids += 1
    print(grids, "grids,", total, "cut intervals, all exact checks passed")
