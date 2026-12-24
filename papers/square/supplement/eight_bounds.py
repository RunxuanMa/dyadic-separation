"""Eight points in a square. Reproduce the eight finite checks in the proof.
Python 3.8+ with the standard library. No floating point, no sampled positions.
"""
from itertools import combinations, product
from math import isqrt

D = 300000
H, W = D // 2, D // 3

def norm(x, y):
    return isqrt(x*x + y*y)

def bound(hole, k, force=False):
    # h >= k/1000. Each integer pair [lo,hi] encloses a REAL coordinate times D.
    t2 = H**2 + (k*(D//1000))**2
    cells = [i for i in range(9) if i != hole]
    box = [[[W*u, W*(u+1)] for u in (i % 3, i // 3)] for i in cells]
    if force:
        box[1][1][0] = D//4  # hole=4, bottom middle point has y >= 1/4
    for _ in range(8):
        for A, B in combinations(box, 2):
            for j in (0, 1):
                a, b = A[1-j], B[1-j]
                v = max(a[1]-b[0], b[1]-a[0])
                gap = isqrt(max(0, t2-v*v))
                p, q = A[j], B[j]
                if p[1]-q[0] >= gap:
                    if q[1]-p[0] >= gap:
                        continue
                    p, q = q, p
                if q[1]-p[0] < gap:
                    return None
                # Only q >= p + gap is possible.
                p[1] = min(p[1], q[1]-gap)
                q[0] = max(q[0], p[0]+gap)
    # Choose anchors. Any choice gives a valid upper bound.
    c = [(H if hole == 1 and i % 3 == 1 else (a[0] if i % 3 < 2 else a[1]),
          b[0] if i // 3 < 2 else b[1]) for i, (a, b) in zip(cells, box)]
    def psi(i, x, y):
        u, v = c[i]
        return sum(norm(2*x-u-r, 2*y-v-s)+1
                   for j, (r, s) in enumerate(c) if i != j)
    return sum(max(psi(i, x, y) for x, y in product(*B))
               for i, B in enumerate(box))  # upper bound on 2 D S

def target(k):
    # Lower bound on D T(k/1000)
    h = k*(D//1000)
    return (4*D + 2*norm(D,D) + 8*(norm(H,h)+norm(H,D-h))
            + 4*(H-h+norm(H-h,H-h)))

def check():
    for hole, ends in [(0,[0,96]), (1,[0,52,78,98,111])]:
        for k, r in zip(ends, ends[1:]):
            upper, lower = bound(hole, k), 2*target(r)
            print("hole", hole, "range", k, r, "upper", upper, "lower", lower)
            if upper is None or upper >= lower:
                raise ArithmeticError("unexpected bound")
        if bound(hole, ends[-1]) is not None:
            raise ArithmeticError("unresolved tail")
        print("hole", hole, "from", ends[-1], "infeasible")
    if bound(4, 133, True) is not None:
        raise ArithmeticError("unresolved endpoint case")
    print("hole 4 from 133, with an inward offset >= 1/4, infeasible")
    print("PASS")

if __name__ == "__main__":
    check()
