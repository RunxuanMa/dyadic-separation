"""Integer/rational comparisons using the coupled passage bound. Python 3.9+."""
from fractions import Fraction as F
from math import isqrt
import check_j120_lenses as prior

N = 15
H = F(275, 1000)
K = F(4)
TABLE = [
    (190, 193, [
        [598, 1000, 1638, 2336, 3009, 3743, 4599, 2787, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 60, 0, 0, 0, 0, 2109, 5897, 6876, 7877, 4725, 0, 0, 0],
        [0, 0, 0, 106, 1978, 0, 0, 0, 0, 0, 2171, 0, 9873, 9763, 0],
    ]),
    (193, 199, [
        [580, 969, 1519, 2252, 2943, 3618, 4440, 3397, 0, 0, 0, 0, 0, 0, 0],
        [0, 124, 116, 0, 0, 0, 0, 1297, 5753, 6551, 7579, 5481, 0, 0, 0],
        [136, 129, 132, 102, 31, 2, 0, 155, 0, 26, 0, 2824, 10429, 9753, 0],
    ]),
    (199, 210, [
        [545, 911, 1409, 2096, 2753, 3377, 4095, 4541, 0, 0, 0, 0, 0, 0, 0],
        [119, 0, 109, 0, 0, 0, 0, 25, 5198, 6112, 12469, 1562, 0, 0, 0],
        [0, 225, 125, 95, 18, 0, 0, 0, 154, 0, 0, 711, 18694, 0, 2673],
    ]),
]

def gradient():
    for k in range(275):
        lo, hi = k*(prior.U//1000), (k+1)*(prior.U//1000)
        total = 0
        for (x, y), multiplicity in prior.W.items():
            if x:
                d = max(lo-y, y-hi, 0)
                total += F(multiplicity*x, isqrt(x*x+d*d))
        assert total <= 2*19*K


def counts(l, j, multi):
    if multi:
        return 2*max(j, 2*j-4), 2*max(0, j-4), 2*max(0, j-12)
    q = l*l+(j-2)**2
    s = isqrt(q//1)
    s += int(s*s < q)
    a = max(j, min(2*j-4, 1+s))
    b = j-max(0, 4-(l-j)//2)
    assert 0 <= b <= j
    return a, b, b


def prices(l, m, rows):
    assert len(rows) == 3
    assert all(len(row) == N and all(type(x) is int and x >= 0 for x in row)
               for row in rows)
    thresholds = [F(1, 2)-j/(2*l) for j in range(1, N+1)]
    depths = [F(0), F(866, 1000)/m, F(1732, 1000)/m]
    grid = sorted(set(thresholds+depths))
    assert grid[0] == 0 and grid[-1] < F(1, 2)

    def charge(x, y):
        return sum(row[j] for d, row in zip(depths, rows) if y >= d
                   for j in range(N) if x >= thresholds[j])

    p = prior.low(H)
    for x in grid:
        for y in grid:
            assert ((charge(x, y)+charge(y, x))*prior.D
                    <= prior.RATE*max(0, p-prior.high(x, y)))

    values = []
    for k in range(N+1):
        total = 0
        previous = (0, 0, 0)
        for j in range(1, N+1):
            t = counts(l, j, j <= k)
            previous = tuple(map(max, previous, t))
            total += sum(r*w[j-1] for r, w in zip(previous, rows))
        values.append(total)
    return F(min(values), prior.RATE)


def main(grid=64):
    assert type(grid) is int and grid > 0
    prior.constants()
    gradient()
    energy = F(sum(n*prior.floor_sum(x, y) for (x, y), n in prior.W.items()),
               4*prior.D)
    last = 190
    for a, b, weights in TABLE:
        assert a == last < b <= 210
        last = b
        l, m = F(a, 10), F(b, 10)
        q = prices(l, m, weights)
        cap = prior.corner_estimate(m, H, grid)+(K-prior.K)*(H*m+1)/(6*prior.A)
        upper = F(120*prior.high(H), prior.D)-energy+4*cap-2*q
        lower = prior.trial(a)
        print(a, b, "corner up x 1000", -(-1000*cap//1),
              "charge x 10000", q*10000,
              "upper up x 100", -(-100*upper//1), "lower down x 100", 100*lower//1)
        assert upper < lower
    assert last == 210
    print("strict separation through 1/19")


if __name__ == "__main__":
    main()
