
"""Integer checks for group surgery with all three axes loaded outside.

Store paths in q as functions of t. Slopes are 1 on A and 0 on B.
Horizontal reactions include those on gaps of zero length.
"""
from collections import Counter
from itertools import product
from random import Random

L = 7
R = 6*L+4
K = 10*R
D = 4*K
grid = list(range(-K-2, R+3))
u = len(grid)


def slope(a):
    return [y-x for x,y in zip(a,a[1:])]


def reactions(left, a):
    s = slope(a)
    assert set(s) <= {0,1}
    right = [0]+[h+x-y for x,y,h in zip(s,s[1:],left[1:])]+[0]
    assert min(right) >= 0
    return right


def verify(paths, cols, ordered=True):
    for i, a in enumerate(paths):
        assert len(a)==u and reactions(cols[i],a) == cols[i+1]
        if ordered and i:
            assert all(x<=y for x,y in zip(paths[i-1],a))


def generate(n, rng):
    positions = [(rng.randint(-L,L), rng.randrange(2)) for _ in range(n)]
    paths = [[] for _ in range(n)]
    q = [(z+v*grid[0],v) for z,v in positions]
    for t in grid:
        q = sorted(q)
        for row, (p, v) in zip(paths,q):
            row.append(p)
        if abs(t)<=L:
            q = [(p, rng.randrange(2) if rng.randrange(3)==0 else v) for p,v in q]
        q = [(p+v, v) for p,v in q]
    left = [0]*u
    for t in range(1,u-1):
        h = [2*a[t]-a[t-1]-a[t+1] for a in paths]
        left[t] = -min(sum(h[:i]) for i in range(n+1))
        if abs(grid[t])<=L:
            left[t] += rng.randrange(2)
    cols = [left]
    for a in paths:
        cols.append(reactions(cols[-1],a))
    assert all(abs(grid[t])<=R for c in cols for t,z in enumerate(c) if z)
    verify(paths,cols)
    return paths,cols


def code(row, upper):
    i = -1 if upper else 0
    v = row[-1]-row[-2] if upper else row[1]-row[0]
    return (v,row[i]-grid[i]*v)


def switch(paths, cols, i):
    x,y = paths[i:i+2]
    h,k = cols[i],cols[i+2]
    z = y[:]
    sites = [i for i,(b,c) in enumerate(zip(h,k)) if b or c]
    for l,r in zip(sites,sites[1:]):
        for t in range(l+1,r):
            z[t] = min(y[l]+t-l, y[r])
    mixed = code(x,False)[0] != code(y,False)[0]
    if mixed:
        end = sites[0]
        for t in range(end):
            z[t] = y[end]+min(0,grid[t]+K)
    other = [a+b-c for a,b,c in zip(x,y,z)]
    assert all(a<=b for a,b in zip(y[2:],z[2:]))
    mid = reactions(h,z)
    assert all(abs(grid[t])<=R or -K<=grid[t]<-R for t,a in enumerate(mid) if a)
    assert reactions(mid,other) == k
    assert code(z,True) == code(y,True)
    assert code(other,True) == code(x,True)
    if not mixed:
        assert code(z,False) == code(y,False)
        assert code(other,False) == code(x,False)
    else:
        assert abs(code(z,False)[1]-K)<=2*R
        assert abs(code(other,False)[1]+K)<=4*R
    paths[i:i+2] = z, other
    cols[i+1] = mid
    return int(mixed)


def group(paths,cols,selected,side,policy,rng):
    tags = list(selected)
    if side<0:
        paths = [[t-q for q,t in zip(path,grid)] for path in reversed(paths)]
        cols,tags = cols[::-1],tags[::-1]
    else:
        paths,cols = paths[:],cols[:]
    start = sum(1 for row in paths if code(row,True)[0]==0)
    assert not any(code(a,True)[0]==0 for a in paths[start:])
    oldlow = Counter(code(a,False) for a in paths[start:])
    oldtop = Counter((1,code(a,True)[1]+D*b) for a,b in zip(paths[start:],tags[start:]))
    count = 0
    while True:
        free = [k for k in range(start,len(paths)-1) if tags[k] and not tags[k+1]]
        if not free:
            break
        i = rng.choice(free) if policy==0 else free[0 if policy<0 else -1]
        count += switch(paths,cols,i)
        tags[i],tags[i+1] = False,True
    for i in range(start,len(paths)):
        if tags[i]:
            paths[i] = [q+D for q in paths[i]]
    verify(paths,cols)
    assert Counter(code(a,True) for a in paths[start:]) == oldtop
    newlow = Counter(code(a,False) for a in paths[start:])
    assert sum((newlow-oldlow).values()) == sum(tags[start:])+count
    assert all(K-4*R<=z<=D+4*R for v,z in newlow-oldlow)
    if side<0:
        paths = [[t-q for q,t in zip(path,grid)] for path in reversed(paths)]
        cols = cols[::-1]
    return paths,cols,count


def run():
    rng = Random(13507)
    tot = mixed = multiple = 0
    for trial in range(290):
        n = rng.randint(2,15)
        paths,cols = generate(n,rng)
        for a in paths:
            assert all(abs(code(a,s)[1])<=R for s in (False,True))
        masks = (product([False,True], repeat=n) if n<=3 else
                 [rng.choices((True,False),k=n) for _ in range(4)])
        for mask in masks:
            variants = []
            for policy in (-1,1,0):
                p,h,c = group(paths,cols,mask,1,policy,rng)
                p,h,d = group(p,h,mask,-1,policy,rng)
                assert h[0] == cols[0] and h[-1] == cols[-1]
                verify(p,h)
                variants.append((p,h))
            assert variants[0]==variants[1]==variants[2]
            mixed += c+d
            multiple += c+d>=2
            tot += 1
    assert multiple
    print(tot,'group choices;',mixed,'splits;',multiple,'multiple splits; OK')


if __name__ == '__main__':
    run()
