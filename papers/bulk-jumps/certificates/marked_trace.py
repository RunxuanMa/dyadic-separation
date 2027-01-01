"""Finite integer path test for MarkedTrace and symbolic wall conversion.

Use horizontal variable u=U/sqrt(3).  Slants test v +/- u and a
rightward horizontal tests u.  Charge the exact negative parts as slack.
The directed paths may use every forward slant, even without contact.
"""
from fractions import Fraction as Q
from random import Random


def test(seed):
    rng = Random(seed)
    n = rng.randrange(5, 16)
    width = 8*n
    rows = [range(j%2, width+1, 2) for j in range(n+1)]
    marks = {0, n} | {j for j in range(1, n) if rng.random() < .27}
    U, V = [], []
    for j in range(n+1):
        values = {}
        last = rng.randrange(-4, 3)
        for i in rows[j]:
            last += rng.choice([0, 0, 1, 0, -1])
            values[i] = 0 if j in marks else last
        U.append(values)
        v = {}
        for i in rows[j]:
            if j == 0:
                v[i] = rng.randrange(-6, 7)
            else:
                lo = max(V[j-1][k]+(i-k)*(U[j-1][k]-values[i])
                         for k in (i-1, i+1) if k in U[j-1])
                v[i] = lo+rng.choice([0, 0, 0, -1, 1])
        V.append(v)
    # Centre near the right boundary. It is outside the path region.
    C = [u[max(u)] for u in U]
    TV = sum(abs(x-y) for x, y in zip(C, C[1:]))
    hor = sum(max(0, u[i]-u[i+2]) for u in U for i in u if i+2 in u)
    diag = 0
    for j in range(n):
        for i in rows[j]:
            for k in (i-1, i+1):
                if k in U[j+1]:
                    diag += max(0, V[j][i]-V[j+1][k] +
                                (k-i)*(U[j][i]-U[j+1][k]))
    # Track V(start)+sum of all selected horizontal gains. At a marked
    # vertex this must not exceed V(end) plus the total comparison cost.
    cur, count, drops = {}, 0, 0
    for j in range(n+1):
        u, v = U[j], V[j]
        nxt = {}
        for i in sorted((k for k in rows[j] if k <= 2*n), key=v.get):
            if j in marks:
                cur[i] = max(cur.get(i, v[i]), v[i])
            if i not in cur:
                continue
            if j in marks:
                assert cur[i] <= v[i]+diag+2*TV+4*hor
                count += 1
                drops += int(cur[i] > v[i])
            for k in (i-2, i+2):
                if k not in u or k > 2*n or v[k] <= v[i]:
                    continue
                # Unit contacts have |delta u| < |delta v|
                if abs(u[k]-u[i]) > v[k]-v[i]:
                    continue
                val = cur[i] + (v[k]-v[i] if j in marks else 0)
                cur[k] = max(cur.get(k, val), val)
            if j < n:
                for k in (i-1,i+1):
                    if k in U[j+1] and k <= 2*n:
                        nxt[k] = max(nxt.get(k, cur[i]), cur[i])
        cur = nxt
    return count, drops


def scale():
    checks = 0
    for m in (10, 100, 1000):
        for G in (Q(1,8), Q(5,2), Q(10)):
            for E in (Q(129,100), Q(132,100), Q(134,100)):
                for by, Qwall in ((1, Q(1)), (m, Q(4)), (m**2, Q(3,2))):
                    s = Q(7,8)  # the identity is independent of alpha
                    g = G/m
                    ell = m-E*g*g/2
                    n = (11*m*m)//10
                    b = 1-s*n/m**2
                    bx = Qwall*by/(E*g)
                    N = 8*m*g-4*g*g
                    for p in [bx+by-Q(1,4), bx+by]:
                        z = n*g*g*p/(2*ell)
                        assert N*by/z == (2*s*E/(1-b))*(N/G)*(ell/m)*(bx/p)/Qwall
                        checks += 1
    return checks


if __name__ == "__main__":
    results = [test(seed) for seed in range(1000)]
    print("marked endpoints, negative corrections", *map(sum, zip(*results)))
    print("exact normalizations", scale())
