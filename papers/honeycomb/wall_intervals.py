"""Exact finite checks for WallIntervals.md.

Grid coordinates in the examples are multiplied by N. Force components
are multiplied by k. Spatial buckets of width N suffice for all pairs
within a unit distance. General rational paths only test the prefix
inequality. They need not be configurations.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from random import Random
from time import monotonic


def example(k, stacked):
    m = (k*k - 1)//2
    n = m + 1
    layers = (k - 1)//2 if stacked else 1
    assert n*n == m*m + k*k and m >= k + 1
    path = [(0, 0)]
    steps = []
    for i in range(layers):
        dx = m if i % 2 == 0 else -m
        for _ in range(n):
            x, y = path[-1]
            path.append((x+dx, y+k))
            steps.append((dx, k))
        for _ in range(1 if stacked else m-k):
            x, y = path[-1]
            path.append((x, y+n))
            steps.append((0, k))
    grid = defaultdict(list)
    visits = [[], []]
    vertical = [0, 0]
    for i, (x,y) in enumerate(path):
        assert 0 <= x <= n*m and 0 <= y <= n*m
        p, q = x//n, y//n
        contacts = []
        for u in (p-1,p,p+1):
            for v in (q-1,q,q+1):
                for j in grid.get((u,v), ()):
                    a, b = path[j]
                    d2 = (a-x)**2 + (b-y)**2
                    assert d2 >= n*n
                    if d2 == n*n:
                        contacts.append(j)
        assert contacts == ([i-1] if i else [])
        grid[p,q].append(i)
        prev = steps[i-1] if i else (0,0)
        following = steps[i] if i < len(steps) else (0,0)
        fx, fy = prev[0]-following[0], prev[1]-following[1]
        if fx:
            assert x == (n*m if fx > 0 else 0) and abs(fx) == m
            assert y % n == 0
            visits[fx > 0].append(y//n)
        if fy:
            assert y == (n*m if fy > 0 else 0)
            vertical[fy > 0] += abs(fy)
        if i:
            a, b = path[i-1]
            assert prev[0]*(y-b) == prev[1]*(x-a)
            assert prev[0]*(x-a) + prev[1]*(y-b) > 0
            assert x-a != n  # no horizontal contact in either direction
            assert a-x != n
    assert vertical == [k,k]
    assert all(len(v) == layers for v in visits)
    assert (n*n-m*m) == k*k
    intervals = 0
    for wall in visits:
        for i, lo in enumerate(wall):
            for j in range(i,len(wall)):
                # The smallest closed interval including these wall forces
                # also gives the smallest right hand side of (1).
                length = min(m,wall[j]+k) - max(0,lo-k)
                assert k * (j-i+1) <= length
                intervals += 1
    assert visits[0][0] == 0 and min(k,m) == k
    # Height z in the integer coordinates of the wall, with t=z/m.
    # Hinge moment times k, against an independent cut of the path.
    # This checks the identity at all breakpoints. Both sides are
    # linear between consecutive breakpoints.
    moments = set()
    for z in sorted({0, m, *visits[0], *visits[1]}):
        moment = (sum(max(v-z,0) for v in visits[1])
                  - sum(max(v-z,0) for v in visits[0]))
        cut = min(z//(k+1), layers-1)
        offset = min(k, z-cut*(k+1))
        horizontal = k-offset if cut % 2 else offset
        assert moment == k*(layers % 2) - horizontal
        assert abs(moment) <= k
        moments.add(abs(moment))
    assert max(moments) == k
    return len(path), intervals


def forced_moments():
    """Test (6) with variable loads and a very large straight top row.

    Coordinates use a common even denominator. The bent part has the
    geometry of the first example. Its vertical segment is followed by
    a horizontal row across the top of the square. Reflect both axes.
    """
    rng = Random(740329)
    count = 0
    for k in (3,5,7,9,11,13,15):
        m = (k*k-1)//2
        n = m+1
        D = 2*n*m
        raw = [(2*m,2*k),]*n+[(0,2*n)]*(m-k)+[(-2*n,0)]*m
        for sign_x in (-1,1):
            for sign_y in (-1,1):
                points = [(0 if sign_x==1 else D,0 if sign_y==1 else D)]
                stresses = []
                for dx,dy in raw:
                    x,y = points[-1]
                    dx,dy = dx*sign_x,dy*sign_y
                    points.append((x+dx,y+dy))
                    assert dx*dx+dy*dy == (2*n)**2
                    load = rng.randint(1,27) if dy else 10**22
                    stresses.append((dx*load,dy*load))
                assert all(0<=x<=D and 0<=y<=D for x,y in points)
                assert all((x-u)**2+(y-v)**2>(2*n)**2 for i,(x,y) in enumerate(points)
                           for u,v in points[:max(0,i-1)])
                data = []
                for j,(x,y) in enumerate(points):
                    px,py = stresses[j-1] if j else (0,0)
                    ax,ay = stresses[j] if j<len(stresses) else (0,0)
                    wx = px-ax if x in (0,D) else 0
                    wy = py-ay if y in (0,D) else 0
                    assert wx*(x-D//2)>=0 and wy*(y-D//2)>=0
                    data.append((x,y,wx,wy,wx-px+ax,wy-py+ay))
                for i,(_,vy) in enumerate(stresses):
                    if not vy:
                        continue
                    x,y = points[i]
                    u,v = points[i+1]
                    z = (y+v)//2
                    sx = (x+u)//2
                    assert 0<z<D and all(py!=z for px,py in points)
                    lhs = sum(wx*max(0,py-z) for px,py,wx,wy,fx,fy in data)
                    for origin in (0,D//2,D):
                        top = sum(wy*(px-origin) for px,py,wx,wy,fx,fy in data if py==D)
                        cross = abs(vy)*(sx-origin)
                        body = 0
                        for px,py,wx,wy,fx,fy in data:
                            if py>z:
                                value = (py-z)*fx-(px-origin)*fy
                                assert value**2<=((D-z)**2+D**2)*(fx**2+fy**2)
                                body += value
                        assert lhs == top-cross+body
                        count += 1
    print("PASS loaded cut identities",count,flush=True)



def prefixes(seed, trials):
    rng = Random(seed)
    accepted = 0
    sides = 0
    partial = 0
    reversed_y = 0
    while accepted < trials:
        dirs = []
        for i in range(rng.randrange(5,29)):
            t = F(rng.randrange(-14,15),15)
            dirs.append(((1-t*t)/(1+t*t),2*t/(1+t*t)))
        ell = sum(a for a,b in dirs)
        m = -(-ell.numerator//ell.denominator)
        if m < 2 or m-ell > F(1,10) or len(dirs) <= m:
            continue
        cap = F((m+1)**2)/ell - ell
        assert sum(b*b/a for a,b in dirs) >= cap
        accepted += 1
        for edges in (dirs, [(a,-b) for a,b in reversed(dirs)]):
            left = cap
            flat = rise = dist = F(0)
            for a,b in edges:
                price = b*b/a
                f = min(1,left/price) if price else 1
                flat += f*a
                rise += f*b
                dist += f*abs(b)
                left -= f*price
                assert abs(rise) <= dist and dist*dist <= flat*(cap-left) <= ell*cap
                if not left:
                    partial += f != 1
                    reversed_y += abs(rise) < dist
                    break
            assert not left
            sides += 1
    print('PASS rational paths', accepted, 'prefixes', sides,
          'fractional last step', partial, 'changed vertical sign', reversed_y, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not run with -O.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, default=27)
    parser.add_argument('--trials', type=int, default=300)
    parser.add_argument('--seed', type=int, default=3911)
    args = parser.parse_args()
    assert args.through >= 3 and args.trials >= 0
    tic = monotonic()
    cases = vertices = intervals = 0
    for k in range(3,args.through+1,2):
        for stack in (False,True):
            v,i = example(k,stack)
            vertices += v
            intervals += i
            cases += 1
    print('PASS balanced networks', cases, 'vertices', vertices, 'intervals', intervals,flush=True)
    forced_moments()
    prefixes(args.seed,args.trials)
    print('elapsed',round(monotonic()-tic,2))
