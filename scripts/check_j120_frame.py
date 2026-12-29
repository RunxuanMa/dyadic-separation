"""Exact arithmetic checks for papers/square/J120-frame-zh.md.

No input data or optimization packages. All root bounds are rational.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt


def bracket(x):
    scale = 10**21
    m = isqrt((x*scale**2)//1)
    return F(m, scale), F(m+1, scale)


def constants():
    a, A = bracket(F(3, 4))
    v, V = bracket(F(121, 482))
    h, H = bracket(F(361, 482))
    l, L = 19*v, 19*V
    assert h > V and v > F(1, 2)
    assert 11*H > l and 11*h < L
    e = F('1e-6')
    r = F('.06')
    b = F('.10')
    # Span, strip widths and covering of the exterior.
    assert F('.018') < l-9-V < L+e-9-v < F('.019')
    assert F('.827')**2 + (V+r)**2 < 1
    assert F('.994')**2 + b**2 < 1
    assert L+e-10*F('.827') < F('1.25')
    assert L+e-v+r-8*F('.994') < F('1.128')
    assert F('1.25')**2+(V+r)**2 < 2
    assert F('1.128')**2+b**2 < 2
    assert (F('1.25')/2)**2+(V+r)**2 < 1
    assert (F('1.128')/2)**2+b**2 < 1
    assert (V+r)**2+b**2 < 1
    assert 1/(h*(1-V*(V+r)+h*F('.827'))) < F('.806')
    # In D-kR use the lower bound (5) for the coefficient
    # -(h/alpha-k) of the sum of signed changes.
    for k, row in [
        ('0', ('.27315', '2.116', '1.909', '1.54', '1.14')),
        ('.62', ('.019', '1.253', '.66', '.47', '1.14')),
    ]:
        k = F(k)
        u = (h/A-k)*F(19, 11)
        U = (H/a-k)*F(19, 11)
        assert u > V/a  # coefficient of Z_e is nonpositive
        C = 198*(2*V*H/a-1)-22*k*(l-9-V)
        C += ((4*L-2*v+2*e)/a+2*U)*e
        Q = F('.806')*U + (V/h+F('.806')*r)/a
        O = 2*(F('.827')/A-k)
        S = u-F('.16')/a
        Z = F('.994')/A
        assert C < F(row[0]) and Q < F(row[1])
        assert O > F(row[2]) and S > F(row[3]) and Z > F(row[4])
    assert b+2*r == F('.22')
    assert F('.27315')+F('2.116')*22*r**2 < F('.441')
    assert F('1.909')-F('2.116')*F('.22') > F('1.44')
    assert F('.22')+F('.019')-r == F('.179')
    assert r-F('.018') == F('.042')
    assert 1-F('.042')*F(19, 11)*F('.806') > F('.941')
    assert 22*r*F('.019')+F('.042')*F(19, 11)*2*e < F('.025081')
    m = F('1.253')/F('.941')
    assert F('.019')+m*F('.025081') < F('.054')
    assert F('.66')-m*F('.179') > F('.41')
    assert m*2*r < F('.62')
    # Sector counts and guaranteed direction of each boundary turn.
    assert F('.441')/F('1.54') < F('.287')
    t = F('.101')
    assert t-t**3/6 > b
    assert V+r < F('.562')
    assert (V+r-F('.5'))/F('.827') < F('.075')
    assert 1/F('.827') < F('1.21')
    assert F('.202')+F('1.21')*F('.441')/F('1.44')+F('.562')*F('.287') < 1
    assert 2*A < F('1.733') and 3/F('3.14') < F('.96')
    for k, j in [('1.44', '1.21'), ('1.54', '.562')]:
        assert F('1.733')*F(k) > F('.96')*F(j)
    assert F('1.733')*F('.441')+F('.96')*F('.202') < 1
    # Face bounds, missing boundary incidences and the reflected path.
    t = F('1.079')
    assert t*t*(4-t*t)/3 > (1+F('.62')*(t-1))**2
    assert F(4, 3) > F('1.15')**2 and F(7, 3) > F('1.46')**2
    assert F('.46') > F('.62')*(t-1)+F('.30')
    assert 1/(8*A)-F('.62')*(t-1) > F('.09')
    assert F('.054')/F('.15') == F('.36')
    assert 4*V < F('.41')/F('.15')
    assert F('2.287') < F('.47')/F('.15')
    assert 8*H < F('1.14')/F('.15')
    assert (L+e)**2*(1-2*F('1e-7')) > L**2
    s = F('1.06e-7')
    assert 1-(l/(l+e))**2 < 2*s
    assert (F('.36')+836*s)/(4*v) < F('.18')
    print("constants and maximum displacement < .18 verified")


def mesh():
    rows = [[(i, j) for i in range(j % 2, 20, 2)] for j in range(12)]
    sites = sum(rows, [])
    left = [row[0] for row in rows]
    right = [row[-1] for row in rows]
    rim = rows[0]+right[1:-1]+rows[-1][::-1]+left[-2:0:-1]
    assert len(rim) == len(set(rim)) == 40
    links = [*zip(rim, rim[1:]+rim[:1])]
    boundary = {tuple(sorted(edge)) for edge in links}
    edges = {(a, b) for a, b in combinations(sorted(sites), 2)
             if (a[0]-b[0])**2+3*(a[1]-b[1])**2 == 4}
    degrees = Counter()
    uses = Counter()
    for tri in combinations(sorted(sites), 3):
        ab = set(combinations(tri, 2))
        if ab <= edges:
            assert sum(a[1] == b[1] for a, b in ab) == 1
            degrees.update(tri)
            uses.update(ab)
    assert len(edges) == 317 and boundary <= edges
    assert sum(degrees.values()) == 3*198
    for a, b in edges:
        assert uses[a, b] == 2-int((a, b) in boundary)
        if a[1] == b[1]:
            assert uses[a, b] == 2-int(a[1] in (0, 11))
    assert all(degrees[a] == 6 for a in set(sites)-set(rim))
    for i, p in enumerate(rim):
        a, b = rim[i-1], rim[(i+1) % len(rim)]
        u, v = a[0]-p[0], a[1]-p[1]
        x, y = b[0]-p[0], b[1]-p[1]
        # Sign and cosine of the interior angle from p->b to p->a.
        k = degrees[p]
        assert u*x+3*v*y == (4, 2, -2, -4, -2, 2)[k]
        assert x*v-y*u == (0, 2, 2, 0, -2, -2)[k]
    os, zs, inners = Counter(), Counter(), Counter()
    for p, q in links:
        if p[1] == q[1]:
            zs.update((p, q))
        else:
            (outer,) = [a for a in (p, q) if a[0] in (0, 19)]
            os[outer] += 1
            (inner,) = [a for a in (p, q) if a != outer]
            inners[inner[1]] += 1
    assert [inners[j] for j in range(12)] == [1]+[2]*10+[1]
    reactions = {a: [0, 0] for a in sites}
    for a, b in edges:
        if a[1] != b[1]:
            for r in (0, 1):
                reactions[a][r] += b[r]-a[r]
                reactions[b][r] += a[r]-b[r]
    misses = []
    for a, (dx, dy) in reactions.items():
        i, j = a
        assert dx == os[a]*(1 if i == 0 else -1)
        if j not in (0, 11):
            assert dy == zs[a] == 0
        else:
            excess = dy*(1 if j == 0 else -1)-zs[a]
            if excess:
                assert excess == 1
                misses.append(a)
    assert sorted(misses) == [(1, 11), (18, 0)]
    print("120 sites, 40 boundary sites, 198 faces, 22 slanted boundary edges")
    print("extra vertical reactions:", sorted(misses))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    constants()
    mesh()
