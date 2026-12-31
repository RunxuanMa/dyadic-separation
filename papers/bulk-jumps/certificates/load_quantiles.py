"""Check the finite inequalities underlying LoadQuantiles and LocalChords.

The rows and BV profiles are synthetic, not packings. All estimates are
checked in integer or rational arithmetic.
"""
from fractions import Fraction as F
from random import Random


def check_table(rng):
    n, r = rng.randint(1, 12), rng.randint(2, 62)
    width = 10*n
    # Total spatial integral of density, divided by width, is at most one.
    q = [0]*r
    for _ in range(rng.randint(1, width)):
        q[rng.randrange(r)] += 1
    if r >= 8:
        # A row crossing several quantiles should not be inserted twice.
        for j in range(1, r//2):
            q[0] += q[j]
            q[j] = 0
    table = {0, r-1, rng.randrange(r)}
    level, s = 1, 0
    for i, a in enumerate(q):
        s += a
        while n*s >= level*width:
            level += 1
            table.add(i)
    assert len(table) <= n+3
    # Make a path with |Delta U| <= Delta V.
    u = [rng.randrange(-3, 4)]
    v = [0]
    for i in range(1, r):
        step = rng.randrange(-3, 4)
        u.append(u[-1]+step)
        v.append(v[-1]+abs(step)+rng.randrange(2))
    # q[i] is the mass of row i. Evaluate at an independent spatial point.
    point = [rng.randint(0, 5) if a else 0 for a in q]
    knots = sorted(table)
    err, max_gap = F(0), 0
    for a, b in zip(knots, knots[1:]):
        gap = range(a+1, b)
        assert n*sum(q[a+1:b]) <= width
        max_gap = max(max_gap, sum(point[a+1:b]))
        for j in gap:
            z = F(u[a]*(b-j)+u[b]*(j-a), b-a)
            assert abs(u[j]-z) <= 2*(v[b]-v[a])
            err += point[j]*abs(u[j]-z)
    assert err <= 2*(v[-1]-v[0])*max_gap


def check_bv(rng):
    width = 84
    profiles = [[0]*width for _ in range(8)]
    for row in profiles:
        for _ in range(7):
            pos = rng.randrange(width)
            row[pos] += rng.randrange(1, 50)
    atoms = [max(abs(f[j+1]-f[j]) for f in profiles) for j in range(width-1)]
    cap = max(sum(f) for f in profiles)
    for radius in (1, 3, 9, 18):
        total = 0
        for x in range(radius, width-radius):
            mx = max(f[x] for f in profiles)
            cost = sum(atoms[x-radius:x+radius])
            assert (2*radius+1)*(mx-cost) <= cap
            total += mx
        assert total*(2*radius+1) <= (width-2*radius)*cap + (
            2*radius*(2*radius+1)*sum(atoms))


def test_sign(rng):
    # Pointwise denominator check before passing to the measure limit.
    p = [rng.randrange(20) for _ in range(20)]
    u = [rng.randrange(-5, 6) for _ in p]
    eps = [rng.choice((-1, 1)) for _ in u[:-1]]
    cut = rng.randrange(max(u[0], u[-1]), 7)
    k, h = [min(z, cut) for z in u], [max(z-cut, 0) for z in u]
    def angular(v):
        return sum(e*(b-a) for a, b, e in zip(v, v[1:], eps))
    vin, vout = rng.randrange(30), rng.randrange(30)
    H = 2*sum(p)
    slack = vout-vin-H+angular(u)
    assert H+vin-vout-angular(k) == angular(h)-slack
    on = rng.sample(range(len(p)), rng.randrange(len(p)+1))
    neg = sum(p[j] for j in on if u[j] <= cut)
    high = sum(p[j] for j in on if u[j] > cut)
    assert sum(p)+neg+high <= H


if __name__ == "__main__":
    rng = Random(91431)
    for it in range(1200):
        check_table(rng)
        check_bv(rng)
        test_sign(rng)
    print(it+1, "load partitions, BV budgets, and clipped-power signs OK")
