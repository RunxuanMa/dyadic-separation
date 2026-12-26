"""Static upper certificates for every strict competitor at d6, e6, d7.

Run python3 -I scripts/check_mirror_competitors.py. See MirrorCompetitors.md
for the three local exclusions and the half-plane identities. Coordinates
are enclosed once, then the subdivision uses integers throughout.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path
from runpy import run_path

arithmetic = run_path(str(Path(__file__).with_name("check_surface_exchange.py")))
root, bounds = arithmetic["root"], arithmetic["bounds"]
D = 3_000_000
O, K, Y, Z = (0, 0), (1, 0), (0, 1), (1, 1)


def examples():
    """Return the spacing, closed witness and right branch limit."""
    t = (root(7)-1)/3
    h = (1-t)/2
    b = root(2*t-1)
    yield "d6", t, [O, K, Y, Z, (F(1, 2), h), (F(1, 2), 1-h)], [
        O, (t, 0), (1, b), Z, Y, (F(1, 2), 1-h)]
    t = 2-root(2)
    r = root(t*t/(1+t*t)-F(1, 4))
    c, d = t/2+r, F(1, 2)-t*r
    assert 0 < c.lo <= c.hi < F(1, 2) and 0 < d.lo <= d.hi < t.lo
    yield "e6", t, [O, (t, 0), (1, 1-t), Z, (1-t, 1), (0, t)], [
        O, Y, (t, 1), (1, t), K, (c, d)]
    t = root(2-root(3))
    h = 1-root(3)/2
    b = root(2*t-1)
    yield "d7", t, [O, K, Y, Z, (F(1, 2), h), (F(1, 2), 1-h), (h, F(1, 2))], [
        Y, Z, (b, 0), (1-b, 0), (0, 1-t), (1, 1-t), (F(1, 2), 1-h)]


# Each entry is a list of (n-1)-site reference sets in thousandths.
ANCHORS = {
    "d6": [
        [(0, 0), (549, 0), (1000, 312), (1000, 1000), (0, 1000)],
        [(0, 0), (1000, 312), (1000, 1000), (451, 1000), (0, 688)],
        [(0, 0), (1000, 312), (1000, 1000), (0, 1000), (500, 774)],
        [(0, 0), (0, 612), (612, 0), (388, 1000), (1000, 388)]],
    "e6": [[(0, 0), (586, 1000), (1000, 586), (1000, 0), (367, 457)]],
    "d7": [[(1000, 1000), (188, 0), (812, 0), (0, 482), (1000, 482), (500, 866)]]
}
GAPS = {"d6": 75, "e6": 35, "d7": 115}
BAD = {
    "d6": [(0, 0), (550, 0), (1000, 317), (1000, 1000), (450, 1000), (0, 683)],
    "d7": [(0, 0), (1000, 1000), (0, 800), (800, 0), (1000, 480), (480, 1000),
           (400, 332)]
}


def scaled(pts):
    return tuple((x*(D//1000), y*(D//1000)) for x, y in pts)


def enclose(pts):
    def component(a):
        v = bounds(a)*D
        k = round(v.lo)
        assert k-1 <= v.lo <= v.hi <= k+1
        return k
    return tuple((component(x), component(y)) for x, y in pts)


def sqdist(p, q):
    return (p[0]-q[0])**2+(p[1]-q[1])**2


def energy(pts):
    return sum(isqrt(sqdist(p, q)) for p, q in combinations(pts, 2))


def cross(A, B):
    return sum(isqrt(sqdist(p, q)) for p in A for q in B)


def transform(box, k):
    x, u, y, v = box
    if k & 1:
        x, u, y, v = y, v, x, u
    if k & 2:
        x, u = D-u, D-x
    if k & 4:
        y, v = D-v, D-y
    return x, u, y, v


def image(pts, k):
    return tuple(sorted(transform((x, x, y, y), k)[::2] for x, y in pts))


# Exact strict competitors in millionths for testing the deletion anchors.
DELETE_TESTS = {
    "d6": [(0, 0), (548684, 0), (1000000, 312038), (1000000, 1000000),
           (0, 1000000), (500000, 774049)],
    "e6": [(0, 0), (0, 1000000), (585796, 1000000), (1000000, 585762),
           (993676, 0), (366963, 456613)],
    "d7": [(0, 1000000), (1000000, 1000000), (188351, 0), (811649, 0),
           (0, 482262), (1000000, 482262), (500000, 865640)]
}


def check_deletions(name, m, X):
    n = len(X)
    R = tuple((3*x, 3*y) for x, y in DELETE_TESTS[name])
    assert len(R) == n and all(0 <= x <= D for row in R for x in row)
    assert min(sqdist(p, q) for p, q in combinations(R, 2)) > (m+1)**2
    witness_upper = energy(X)+5*n*(n-1)//2
    def lower(Q):
        q = len(Q)
        return (min(cross(image(R, k), Q) for k in range(8))
                -2*n*q-energy(Q)-5*q*(q-1)//2-witness_upper)
    for i in range(n):
        assert lower(X[:i]+X[i+1:]) > D//10
    if name == "d7":
        missing = (D-X[6][0], X[6][1])
        assert lower(X+(missing,)) > D//4
    print(f"{name} deletion anchors all exceed the witness by > 1/10")


def check_failure(name, m, X, P):
    # Y is exact. X and P have coordinate errors <= 1, so point errors < 2.
    R = scaled(BAD[name])
    n = len(X)
    assert len(R) == n and all(0 <= x <= D for row in R for x in row)
    assert min(sqdist(p, q) for p, q in combinations(R, 2)) > (m+1)**2
    U = image(P, 2)
    lower = min(cross(image(R, k), P+U) for k in range(8))-4*n*n
    upper = cross(P, U)+5*n*n
    witness_upper = energy(X)+5*n*(n-1)//2
    gap = 200 if name == "d6" else 90
    assert lower-upper > 2*(witness_upper+gap*(D//1000))
    print(f"{name} single mirror bound exceeds the witness by > {gap}/1000")


def masks(n):
    cells = [(x, x+D//3, y, y+D//3)
             for x in range(0, D, D//3) for y in range(0, D, D//3)]
    for mask in combinations(cells, n):
        if all(tuple(sorted(transform(b, k) for b in mask)) >= mask for k in range(8)):
            yield mask


def exclude_patterns(name, mask, X):
    # d7 uses only the three corner sites and their two adjacent side sites.
    subset = [X[i] for i in (0, 1, 2, 4, 6)] if name == "d7" else X
    for k in range(8):
        pairs = []
        for a, b in image(subset, k):
            for i, (x, u, y, v) in enumerate(mask):
                if x <= a <= u and y <= b <= v:
                    pairs.append((i, a, b))
                    break
        if len(pairs) == len(subset) and len({i for i, _, _ in pairs}) == len(pairs):
            yield pairs


def separate(boxes, min_sq):
    """Narrow a coordinate when the sign of its pair difference is forced."""
    boxes = [list(b) for b in boxes]
    for _ in range(8):
        changed = False
        for i, a in enumerate(boxes):
            for j in range(i):
                b = boxes[j]
                for k, other in ((0, 2), (2, 0)):
                    far = max(a[other+1]-b[other], b[other+1]-a[other])
                    need = min_sq-far**2
                    if need <= 0:
                        continue
                    d = isqrt(need)
                    ab = a[k]+d <= b[k+1]
                    ba = b[k]+d <= a[k+1]
                    if not ab and not ba:
                        return None
                    if ab and ba:
                        continue
                    left, right = (a, b) if ab else (b, a)
                    if left[k+1] > right[k+1]-d:
                        left[k+1] = right[k+1]-d
                        changed = True
                    if right[k] < left[k]+d:
                        right[k] = left[k]+d
                        changed = True
        if not changed:
            break
    return [tuple(b) for b in boxes]


def certify(name, m, X, P, mirror=False):
    n = len(X)
    gap = 3 if mirror else GAPS[name]
    threshold = energy(X)-4*n*(n-1)//2-gap*(D//1000)
    if mirror:
        assert name == "e6"
        # Bound twice the score. P+U are rounded, so reduce the lower
        # cross term by 4 n^2 and allow 4 n^2 more in the variable term.
        U = image(P, 2)
        anchors = {image(P+U, k): 2*threshold+cross(P, U)-8*n*n for k in range(8)}
    else:
        anchors = {}
        for raw in ANCHORS[name]:
            Q = scaled(raw)
            assert len(Q) == n-1
            for k in range(8):
                anchors[image(Q, k)] = threshold+energy(Q)

    @lru_cache(maxsize=50000)
    def at_vertex(x, y):
        return tuple(sum(1+isqrt(sqdist((x, y), p)) for p in Q) for Q in anchors)

    radius = D//(101 if name == "e6" else 51)
    assert radius+1 < D//(100 if name == "e6" else 50)
    nodes = excluded = impossible = bounded = 0

    def work(boxes, forbidden):
        nonlocal nodes, excluded, impossible, bounded
        nodes += 1
        boxes = separate(boxes, m*m)
        if boxes is None:
            impossible += 1
            return
        for pattern in forbidden:
            if all(a-radius <= boxes[j][0] and boxes[j][1] <= a+radius and
                   b-radius <= boxes[j][2] and boxes[j][3] <= b+radius
                   for j, a, b in pattern):
                excluded += 1
                return
        corners = [(at_vertex(x, y), at_vertex(x, v), at_vertex(u, y), at_vertex(u, v))
                   for x, u, y, v in boxes]
        for i, bound in enumerate(anchors.values()):
            upper = sum(max(a[i], b[i], c[i], d[i]) for a, b, c, d in corners)
            if upper < bound:
                bounded += 1
                return
        width, k, j = max((b[k+1]-b[k], k, j) for j, b in enumerate(boxes) for k in (0, 2))
        assert width >= 2, "Unresolved box"
        mid = boxes[j][k]+width//2
        for side in (0, 1):
            b = list(boxes[j])
            b[k+side] = mid
            work(boxes[:j]+[tuple(b)]+boxes[j+1:], forbidden)

    roots = list(masks(n))
    assert (D//3)**2*2 < m*m
    for mask in roots:
        work(mask, list(exclude_patterns(name, mask, X)))
    assert nodes+len(roots) == 2*(bounded+impossible+excluded)
    mode = "mirror" if mirror else "n-1"
    print(f"{name} {mode}: gap >= {gap}/1000, {len(roots)} roots, {nodes} nodes, "
          f"{impossible} infeasible, {excluded} excluded, {bounded} score bounds")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    for name, t, x, p in examples():
        m = t.lo*D//1
        assert m <= t.lo*D <= t.hi*D < m+1
        X, P = enclose(x), enclose(p)
        check_deletions(name, m, X)
        if name in BAD:
            check_failure(name, m, X, P)
        else:
            certify(name, m, X, P, mirror=True)
        certify(name, m, X, P)


if __name__ == "__main__":
    main()
