"""Integer coordinates and exact comparisons for MovingFront.md.

No third-party dependencies. Run with --points N to print the N sites as
integer numerators, with the common denominator on the first line.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
from math import isqrt

H = 10**15
# m, k, starting column, enlarged side, min distance in the cited table.
EXAMPLES = [
    (30, 35, 30, "30.4843636558", "0.032800467997"),
    (42, 49, 21, "42.4974025879", "0.023530639311"),
    (44, 51, 0, "44.4693399737", "0.022484512210"),
    (49, 57, 25, "49.4919698211", "0.020203721383"),
    (58, 67, 58, "58.4565135570", "0.017103515320"),
    (63, 73, 63, "63.4799073496", "0.015749655692"),
    (68, 79, 34, "68.4966102866", "0.014598925104"),
    (70, 81, 0, "70.4741603939", "0.014185894239"),
    (75, 87, 38, "75.4919044281", "0.013245568756"),
    (77, 89, 39, "77.4687592428", "0.012904587203"),
    (82, 95, 82, "82.4869116398", "0.012121814100"),
    (84, 97, 84, "84.4637207080", "0.011835551247"),
    (87, 101, 87, "87.4993550241", "0.011428640699"),
    (89, 103, 89, "89.4819727205", "0.011173806549"),
]


def ceil_root(z):
    r = isqrt(z)
    return r+int(r*r < z)


def make(m, k, start, length, a=None):
    """Units are 1/H of the required minimum separation."""
    N = m+1
    L = int(Fraction(length)*H)
    d = L-m*H
    assert 0 < d < H//2 and (H//2-d) % 2 == 0
    q = (H//2-d)//2
    s = ceil_root(q*(2*H-q))
    if a is None:
        a = (k-N)//2
    assert 0 <= a and a+N <= k
    high = set()
    rows = []
    for j in range(k+1):
        if j == a+1:
            high = {start}
        elif j > a+1:
            high |= {(i+2*((j-1) % 2)-1) % N for i in high}
        c = [0]
        for i in range(m):
            c.append(c[-1]+int((i in high) != (i+1 in high)))
        assert max(c) <= 2
        rows.append([(i*H+(j % 2)*(d+c[-1]*q)-q*c[i], s*int(i in high))
                     for i in range(N)])
    assert len(high) == N
    gaps = []
    for j, (row, upper) in enumerate(zip(rows, rows[1:])):
        gaps.append(max(ceil_root(max(0, H*H-(upper[l][0]-x)**2))+y-upper[l][1]
                        for i, (x, y) in enumerate(row)
                        for l in (i, i+2*(j % 2)-1) if 0 <= l < N))
    spare = L-s-sum(gaps)
    assert spare > 0
    gaps[k//2] += spare
    out = []
    height = 0
    for j, row in enumerate(rows):
        if j:
            height += gaps[j-1]
        out.extend((x, y+height) for x, y in row)
    return out, L


def verify(points, L, n):
    """Independent check using square bins. No row assumptions."""
    assert len(points) == n
    bins = {}
    for x, y in points:
        assert 0 <= x <= L and 0 <= y <= L
        i, j = x//H, y//H
        for u in range(i-1, i+2):
            for v in range(j-1, j+2):
                for a, b in bins.get((u, v), ()):
                    assert (x-a)**2+(y-b)**2 >= H**2
        bins.setdefault((i, j), []).append((x, y))


def reference(m, k):
    return m*H+(isqrt(k*k*(1+k*k-m*m)*H*H)-m*H)//(1+k*k)


def score_bound(m, k, points, L):
    """Lower bound S(Y)-S(X) by projecting Y on approximate X directions."""
    # T/H is the straight array's side rounded down in the enlarged square.
    T = reference(m, k)
    assert m*H < T < m*H+H//2
    # Approximate coordinates of T*X and T*Y. Point errors <= k+1 and 2.
    Y = [(x*T//L, y*T//L) for x, y in points]
    d = T-m*H

    @lru_cache(None)
    def sums(h, phase):
        px, py, upper = [0], [0], [0]
        dy = h*(T//k)
        for t in range(-m, m+1):
            dx = t*H+phase*d
            r = ceil_root(dx*dx+dy*dy)
            def component(z):
                return (1 if z >= 0 else -1)*(abs(z)*H//r) if r else 0
            px.append(px[-1]+component(dx))
            py.append(py[-1]+component(dy))
            upper.append(upper[-1]+r)
        return px, py, upper

    total = 0
    for j in range(k+1):
        for r in range(k+1):
            gx, gy, cost = sums(j-r, j % 2-r % 2)
            for i in range(m+1):
                lo, hi = i, i+m+1
                x, y = Y[j*(m+1)+i]
                total += (gx[hi]-gx[lo])*x+(gy[hi]-gy[lo])*y
                total -= (cost[hi]-cost[lo])*H//2
    n = len(Y)
    return (Fraction(total, H)-n*(n-1)*(k+3))/T


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--points", type=int)
    parser.add_argument("--score", action="store_true",
                        help="export the second packing instead (with --points)")
    args = parser.parse_args()
    seen = set()
    for m, k, start, length, table in EXAMPLES:
        n = (m+1)*(k+1)
        if args.points is not None and args.points != n:
            continue
        assert n not in seen
        seen.add(n)
        points, L = make(m, k, start, length)
        verify(points, L, n)
        t = Fraction(H, L)
        threshold = t*10**12//1
        assert Fraction(threshold, 10**12) > Fraction(table)
        # Different choice of length to beat both spacing and score of X.
        T = reference(m, k)
        size = (T//10**5)*10**5-10**7
        p, a = (m, 0) if n == 2150 else (start, None)
        competitors, side = make(m, k, p, Fraction(size, H), a)
        verify(competitors, side, n)
        assert side < T
        gain = score_bound(m, k, competitors, side)
        assert gain > 1
        if args.points is not None:
            if args.score:
                points, L = competitors, side
            print(L)
            for x, y in points:
                print(x, y)
            return
        print(n, "first t >= 0.%012d" % threshold, "second gain >=", gain//1)
    assert len(seen) == 14


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    main()
