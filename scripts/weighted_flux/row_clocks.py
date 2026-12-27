"""Exact certificate for RowClocks.md. Standard library, Python 3.10+, no -O."""
from itertools import accumulate, product
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run without -O.")

M, H, K, TARGET = 40, 20, 2077, 17_330_000
P = [
    0, 28701, 61527, 138672, 242580, 368598, 522700, 711252,
    930776, 1138257, 1405256, 1700360, 2055349, 2209451, 2246920,
    2331961, 2409984, 2454471, 2578051, 3097996, 3646046, 4194097,
    4714042, 4742745, 4836552, 4914574, 4956624, 5082642, 5236744,
    5591733, 5886837, 6153836, 6332868, 6517583, 6769392, 6923494,
    6960964, 7046004, 7124027, 7168514, 7292094,
]
INCREMENTS = [
    0, 0, 0, 129062, 195313, 88950, 0, 0, 224039, 0, 781512, 0,
    0, 696074, 462804, 63533, 7135, 0, 0, 59478,
]
L = list(accumulate([0] + INCREMENTS + [0]*H))
W = [P[i]+L[H]-L[M-i] for i in range(M+1)]
assert len(P) == len(L) == M+1 and L[H] == L[M]
assert min(INCREMENTS) >= 0 and H*2 == M
assert all(P[i]+P[j] <= P[i+j] for i in range(M+1) for j in range(M-i+1))
assert W[0] == P[0] == 0 and min(P[1:]) > 0
assert TARGET**2 > 3*W[M]**2
assert P[H]+P[1]*(K-M*M) >= TARGET   # second largest at most one
print("Column price", W[M], "minimum row price", TARGET)


def head(i, j, q):
    """One largest i followed by q copies of j. All other entries cost W."""
    assert H <= i <= M and 0 <= j <= i and q >= 1
    return (i*i+q*j*j, W[i]+P[j]+(q-1)*W[j]+max(0, L[j]-L[M-i]))


def segment(a, b, table):
    """Remaining entries integral. Check all possible integer residual energies."""
    global interpolations
    (u, p), (v, r) = sorted((a, b))
    assert p+table[max(0, K-u)] >= TARGET
    assert r+table[max(0, K-v)] >= TARGET
    if p >= r:
        return
    for left in range(max(0, K-v+1), K-u):
        assert ((table[left]-TARGET)*(v-u)
                + p*(v-K+left) + r*(K-left-u)) >= 0
        interpolations += 1


# Minimum price on the integer grid, and with one interpolated coordinate,
# for each *lower* bound on total (linearly interpolated) square.
D = [0]+[10**15]*K
G = D.copy()
interpolations = groups = 0
for j in range(1, M+1):
    for k in range(1, K+1):
        D[k] = min(D[k], W[j]+D[max(0, k-j*j)])
    # If j occurs as an integral endpoint, it may be repeated. Otherwise
    # either the old table suffices or the interpolated entry lies in (j-1,j).
    gap = 2*j-1
    for k in range(1, K+1):
        G[k] = min(G[k], D[k], W[j]+G[max(0, k-j*j)])
        for e in range((j-1)**2+1, min(k+1, j*j)):
            amount = W[j-1]+(W[j]-W[j-1])*(e-(j-1)**2)//gap
            G[k] = min(G[k], amount+D[k-e])
    if j == H:
        assert G[K] >= TARGET
    for i in range(max(j, H), M+1):
        e, cost = head(i, j, 1)
        assert cost+G[max(0, K-e)] >= TARGET
        if i < M:
            segment(head(i, j, 1), head(i+1, j, 1), D)
        if j == M:
            continue
        # Second largest in (j,j+1), possibly tied. Terms at least j
        # already have enough energy once q*j*j >= K.
        for q in range(1, (K+j*j-1)//(j*j)+1):
            if q*P[j] >= TARGET:
                break
            groups += 1
            bottom = head(i, j, q)
            if i == j:
                segment(bottom, head(i+1, j+1, q), D)
            else:
                segment(bottom, head(i, j+1, q), D)
            if i == M-j and j < H:
                segment(bottom, head(i-1, j+1, q), D)
print("Checked", groups, "tied groups and", interpolations, "interpolations.")

# A two-stage table, with 7 times and 12 spatial steps.
# h=(6-sqrt(11))/5, 1+h^2=6(1-h)^2. The three symbols are 0,h,1.
a, b = F(331662479, 10**8), F(331662480, 10**8)
assert a*a < 11 < b*b and 1+((6-b)/5)**2 > F(128802, 100000)
rows = [[2]*(j+1)+[0]*(11-2*j)+[1]*(j+1) for j in range(6)]
rows.append([2]*6+[2, 1, 2, 1, 2, 1, 2])
assert 12**2 < 3*len(rows)**2
for j, row in enumerate(rows):
    assert len(row) == 13
    types = [tuple(sorted((x, y))) for x, y in zip(row, row[1:]) if x != y]
    assert types == ([(0, 2), (0, 1)] if j < 6 else [(1, 2)]*6)
    if j:
        for i, x in enumerate(row):
            assert x >= max(rows[j-1][max(0, i-1):i+2])
print("Two stages, seven times, twelve spatial steps.")

# Small exhaustive checks of the separate combinatorial inequality.
count = 0
for m, n in [(2, 4), (3, 3)]:
    options = list(product(range(4), repeat=m+1))

    def visit(prev, l, left):
        global count
        if left == 0:
            count += 1
            assert l <= m
            return
        for r in options:
            if prev and any(x < max(prev[max(0, i-1):i+2]) for i, x in enumerate(r)):
                continue
            h = sorted((abs(x-y) for x, y in zip(r, r[1:])), reverse=True)
            # r = 1/4 on the [0,1] height scale. The central band is [1/4,3/4].
            a = sum(x == 3 for x in h)
            visit(r, l+a+int(a == 1 and h[1] > 0), left-1)

    visit((), 0, n)
print("Checked the clock inequality on", count, "small tables.")
