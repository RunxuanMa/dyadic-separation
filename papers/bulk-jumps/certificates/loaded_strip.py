"""Independent decimal checks for the three-row example (finite samples)."""
from decimal import Decimal as D, getcontext
getcontext().prec = 56
one, half = D(1), D("0.5")
s = D(3).sqrt()
alpha = s/2


def pos(a):
    return half+a, (1-(half+a)**2).sqrt()


def step(a):
    # Intersect the two unit circles for the next point:
    # distance to M_i and to the fixed upper/lower port.
    # Work after reflection so that the next is high.
    ux, uy = half-a, 2*alpha-pos(a)[1]
    norm2 = ux*ux + uy*uy
    radius = (1/norm2-D(".25")).sqrt()
    b = a + ux/2 + radius*uy-1
    assert a-2*a*a < b < a
    return b


def vec(x, y):
    return x[0]-y[0], x[1]-y[1]


def dp(x, y):
    return x[0]*y[0]+x[1]*y[1]


def check(n):
    g = half/n
    amps = [g]
    for _ in range(n):
        amps.append(step(amps[-1]))
    bot = [(i-half, -alpha - (3*g if i%2 else 0)) for i in range(n+1)]
    top = [(i-half, alpha + (0 if i%2 else 3*g)) for i in range(n+1)]
    mid = [(i+a, (-1)**(i+1)*(alpha-pos(a)[1])) for i,a in enumerate(amps)]
    port = [(top if i%2 else bot)[i] for i in range(n+1)]
    assert all(abs(dp(w,w)-1) < D("1e-46") for w in map(vec,port,mid))
    # All remaining pairs farther apart horizontally than one are
    # automatically safe. Check the rest, even across two rows.
    count = 0
    ordered = sorted(top+mid+bot)
    for i,p in enumerate(ordered):
        j = i+1
        while j < len(ordered) and ordered[j][0] <= p[0]+1:
            v = vec(ordered[j],p)
            assert dp(v,v) >= 1-D("1e-46")
            count += 1
            j += 1
    dirs = list(map(vec, mid[1:],mid[:-1]))
    assert all(abs(dp(w,w)-1) < D("1e-46") for w in dirs)
    load = [1/dirs[0][0]]
    for i in range(1,n):
        # Solve 2x2 equilibrium with actual directions by determinants.
        a, b, c = dirs[i-1], dirs[i], vec(port[i],mid[i])
        det = lambda x,y: x[0]*y[1]-x[1]*y[0]
        f = load[-1]*det(a,c)/det(b,c)
        l = load[-1]*det(b,a)/det(b,c)
        assert min(f,l) > 0
        for k in range(2):
            assert abs(f*b[k]+l*c[k]-load[-1]*a[k]) < D("1e-45")
        load.append(f)
        flip = -1 if i%2 else 1
        z1, z2 = vec(mid[i-1],port[i]),vec((top if i%2 else bot)[i-1],port[i])
        rays = [(half,flip*alpha),(-alpha,flip*half),(-half,-flip*alpha)]
        for z, pair in ((z1,rays[:2]), (z2,rays[1:])):
            assert dp(z,z) > 1
            assert all(2*dp(z,r)>dp(z,z) for r in pair)
    work = sum(l*d[1]**2 for l,d in zip(load,dirs))/g
    print("steps",n, "pairs", count, "work", round(work,10),
          "end load",round(load[-1]*dirs[-1][0],10))
    return abs(work-D(2)/3)


if __name__ == "__main__":
    errors = [check(n) for n in (50,200,800,3200)]
    assert all(a > 3*b for a,b in zip(errors, errors[1:]))
