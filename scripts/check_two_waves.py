"""Direct examples for the continued moving front in TwoWaves.md."""
from math import isqrt
from pathlib import Path
from runpy import run_path

api = run_path(str(Path(__file__).with_name("check_cross_nodes.py")))
H, r, one = (api[name] for name in ["H", "r", "one"])
inverse, positive, floor_coord = (api[name] for name in ["inverse", "positive", "floor_coord"])


def original(m, k):
    p = (2*m+1-k*r)*inverse(k+2+r)
    d = (one-r*p)/2
    den = m+d
    assert positive(p) and positive(d) and positive(den)
    # Find L/H strictly below ell. Compare squares in Q(sqrt(3)).
    lo, hi = m*H, m*H+H//2

    def fits(length):
        return positive(H*H*den*den-length*length*(1+p*p))

    assert fits(lo) and not fits(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if fits(mid):
            lo = mid
        else:
            hi = mid
    scale = inverse(den)
    points = []
    for j in range(k+1):
        for i in range(m+1):
            x = (i+(j%2)*d)*scale
            y = (j*(r+p)/2+(i%2)*p)*scale
            points.append((floor_coord(x), floor_coord(y)))
    center = (floor_coord((one+scale)/2), floor_coord((one+(r+p)*scale/2)/2))
    return points, center, lo


def make(m, k, L):
    assert m+1 < k < 2*(m+1)
    q = (m*H+H//2-L)//2
    v = isqrt(H*H-(H-q)**2)+1
    rows, high = [], set()
    for j in range(k+1):
        round_no, step = divmod(j, m+1)
        if not step:
            high = set()
        elif step == 1:
            high = {m//2}
        else:
            shift = 1 if (j-1)%2 else -1
            high |= {(i+shift)%(m+1) for i in high}
        assert len(high) == step
        xs = [0]
        for i in range(m):
            turn = (i in high) != (i+1 in high)
            xs.append(xs[-1]+H-q*turn)
        dx = (L-xs[-1]) if j%2 else 0
        rows.append([(x+dx, v*(round_no+(i in high))) for i,x in enumerate(xs)])
    # Compute each required row spacing directly, with integer square roots.
    gaps = []
    for lower, upper in zip(rows, rows[1:]):
        gaps.append(max(isqrt(H*H-(x-u)**2)+1+y-w
                        for x,y in lower for u,w in upper if abs(x-u) < H))
    spare = L-max(y for x,y in rows[-1])-sum(gaps)
    assert spare > 0
    gaps[k//2] += spare
    result = []
    height = 0
    for row, gap in zip(rows, gaps+[0]):
        result.extend((x,y+height) for x,y in row)
        height += gap
    assert all(0 <= x <= L and 0 <= y <= L for x,y in result)
    return result


def compare(m, k, full_floor, filled_floor):
    assert m%4 == k%4 == 0
    X, center, L = original(m, k)
    W = make(m, k, L)
    Z = [(x*H//L, y*H//L) for x,y in W]
    assert len(X) == len(W) == (m+1)*(k+1)
    removed = {j*(m+1)+i for i in [m//2,m//2+1] for j in [k//2,k//2+1]}
    removed.add(len(X)-1)
    keep = sorted(range(len(Z)), key=lambda i: (2*Z[i][0]-H)**2+(2*Z[i][1]-H)**2)
    drop = set(keep[:4])
    full, filled = 0, 0
    for i, ((x,y),(a,b),(u,v)) in enumerate(zip(X,Z,W)):
        for j in range(i):
            c,d = W[j]
            assert (u-c)**2+(v-d)**2 >= H*H
            c,d = X[j]
            old = isqrt((x-c)**2+(y-d)**2)+3
            c,d = Z[j]
            new = isqrt((a-c)**2+(b-d)**2)-3
            full += new-old
            if i not in removed and j not in removed:
                filled -= old
            if i not in drop and j not in drop:
                filled += new
        if i not in removed:
            dist = isqrt((x-center[0])**2+(y-center[1])**2)
            assert (dist-3)*L > H*H
            filled -= dist+3
    assert full//H >= full_floor and filled//H >= filled_floor
    print(len(X), "sites, full gain floor", full//H, "and modified gain floor", filled//H)
    if m == 56:
        # Bound in the other direction for this particular full candidate.
        assert full+12*(len(X)*(len(X)-1)//2) < 0
        print("At 3705 sites this specific full-array comparison is negative.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    compare(56, 64, -441, 938)
    compare(60, 68, 1027, 2592)
