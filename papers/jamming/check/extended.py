"""Independent exact finite checks of the expanded arrays (Python 3.10+).

Coordinates are 2u,2v in units of one diameter. All decisions, including
the binning in the neighbour search, use integers only. The examples
exercise the general argument; they are not an induction on array size.
"""

from collections import defaultdict
from math import isqrt
from pathlib import Path
import sys

if __package__:
    from .verify import Z, zero, r, H, O, orbit, gap, minus, plus, mult, dot, turn
else:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from verify import Z, zero, r, H, O, orbit, gap, minus, plus, mult, dot, turn

RIM = orbit((H, Z(1)))
TIPS = orbit((Z(2), zero))
APOTHEM6 = {3: r, 4: Z(3), 12: 3*H}
WALLS = [(1, 1), (1, -1), (-1, -1), (-1, 1)]


def ordinal(p):
    return tuple((t.a,t.b) for t in p)


def edge(p, q):
    return (p,q) if ordinal(p) < ordinal(q) else (q,p)


def floor_half(t):
    k = isqrt(3 * t.b * t.b)
    return (t.a + (k if t.b >= 0 else -k-1)) // 2


def distances(points):
    grid = defaultdict(list)
    pairs = set()
    for p in points:
        i,j = map(floor_half, p)
        for x in range(i-1,i+2):
            for y in range(j-1,j+2):
                for q in grid.get((x,y), ()):
                    d = gap(p,q) - 4
                    if d == zero:
                        pairs.add(edge(p,q))
                    else:
                        assert d.pos(), (p,q,d)
        grid[i,j].append(p)
    return pairs


def append_grid(face, a, b, width, height):
    for i in range(width):
        for j in range(height):
            u,v = a+2*i,b+2*j
            face((u,v), (u+2,v), (u+2,v+2), (u,v+2))


def bridge(face, x, y, s, vertical=False):
    """A band and both of its triangular strips, including s = 0."""
    def stamp(*pts):
        face(*[(b,a) if vertical else (a,b) for a,b in pts])
    append_grid(stamp,x+H,y-1,s,1)
    for sign in (1,-1):
        q = [(x+H+2*j,y+sign) for j in range(s+1)]
        t = [(x+H-1+2*j,y+sign*(1+r)) for j in range(s+2)]
        for j,p in enumerate(q):
            stamp(p,t[j],t[j+1])
            if j:
                stamp(q[j-1],p,t[j])


def chamber(face, c, parity):
    B = [plus(c,p) for p in RIM]
    if parity is None:
        face(*B)
        return
    A = [plus(c,p) for p in TIPS]
    for j in range(parity,12,2):
        k = (j+2)%12
        face(c,A[j],A[k])
        face(A[j],B[j-1],B[j])
        face(A[j],B[j],B[k-1],A[k])


def sparse_rank(rows):
    """A nonzero square minor under sqrt(3) -> 4 (mod 13) gives a lower bound."""
    basis = {}
    for entries in rows:
        row = {i:x%13 for i,x in entries.items() if x%13}
        while row:
            j = min(row)
            if j not in basis:
                inv = pow(row[j],-1,13)
                basis[j] = {k:x*inv%13 for k,x in row.items()}
                break
            n = row[j]
            for k,t in basis[j].items():
                a = (row.get(k,0) - n*t)%13
                if a:
                    row[k] = a
                else:
                    row.pop(k,None)
    return len(basis)


def grid(m, widths, mask):
    assert len(widths) == m and all(type(s) is int and s >= 0 for s in widths)
    sizes = widths + widths[::-1]
    def step(i):
        return sizes[i%(2*m)]
    c = {0:zero}
    for i in range(2*m+1):
        c[i+1] = c[i]+2*H+2*step(i)
        c[-i-1] = -c[i+1]
    high = 2*c[m]

    def clear(p):
        x,y = p
        return x+y, x-y, high-x-y, high-x+y

    def inside(p):
        return all(not (-t).pos() for t in clear(p))

    pts, data, polygons = set(), defaultdict(list), []
    def face(*cycle):
        n = len(cycle)
        inside_flags = list(map(inside, cycle))
        if not any(inside_flags):
            return
        polygons.append(cycle)
        for k,p in enumerate(cycle):
            if inside_flags[k]:
                pts.add(p)
                if inside_flags[k-1]:
                    q = cycle[k-1]
                    assert gap(p,q) == Z(4)
                    data[edge(p,q)].append(APOTHEM6[n])

    full = 0
    for i in range(-1,2*m+1):
        x = c[i]
        for j in range(-m-1,m+1):
            y = c[j]
            kind = None
            if (i+j)%2 and 0 < i+j < 2*m and 0 < i-j < 2*m:
                a,b = (i+j-1)//2, (i-j-1)//2
                if (a+b)%2 or min(a,b)==0 or max(a,b)==m-1:
                    kind = (mask >> full)&1
                    full += 1
            chamber(face,(x,y),kind)
            append_grid(face,x+1+r,y+1+r,step(i)+1,step(j)+1)
            bridge(face,x,y,step(i))
            bridge(face,y,x,step(j),True)
    return pts, data, clear, full, polygons


def check(widths, mask):
    m,p = len(widths), sum(widths)
    pts, data, clear, f, _ = grid(m, widths, mask)
    assert f == m*m - ((max(m-2,0)**2+1)//2)
    assert len(pts) == 16*m*m + 16*m*p + 2*p*p + 4*m+2*p + 7*f
    assert distances(pts) == set(data)
    g = defaultdict(lambda: O)
    index = {z:i for i,z in enumerate(sorted(pts,key=ordinal))}
    rows, wall = [], 0
    for (u,v), coeff in data.items():
        assert len(coeff) == 2 and all(w.pos() for w in coeff)
        normal = minus(v,u)
        load = mult(sum(coeff,zero),normal)
        g[u] = plus(g[u],load)
        g[v] = minus(g[v],load)
        i,j = 2*index[u],2*index[v]
        a,b = (t.mod() for t in normal)
        rows.append({i:a,i+1:b,j:-a,j+1:-b})
    for z in pts:
        d = clear(z)
        if zero in d:
            assert d.count(zero) == 1
            a,b = WALLS[d.index(zero)]
            assert dot(g[z],(a,b)).pos() and dot(g[z],(-b,a)) == zero
            i = 2*index[z]
            rows.append({i:a,i+1:b})
            wall += 1
        else:
            assert g[z] == O
    assert wall == 8*m+4*p
    assert sparse_rank(rows) == 2*len(pts)
    print(f"Widths {widths}: {len(pts)} disks, {len(rows)} active rows, "
          f"rank {2*len(pts)}, positive stress.")


def main():
    if not __debug__:
        sys.exit("Run without optimization: assertions are part of the checker.")
    for i,widths in enumerate(([0], [1], [0,2], [1,0,1], [0,3,0], [1,0,0,2], [0,1,1,0,3])):
        check(list(widths), (0, -1, 0x342d3d)[i%3])


if __name__ == "__main__":
    main()
