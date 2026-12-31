
"""Check the flat chord, moving clips and the two-direction sampling.

These are exact finite computations.  They do not certify the measure
limits in the proofs.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def chord(rng):
    n, r = rng.randrange(2, 15), rng.randrange(4, 45)
    u = [rng.randint(-12, 12) for _ in range(n+1)]
    u = [u[0]]*r + u
    eps = rng.choices((-1, 1), k=n+r)
    cutoff = rng.randrange(-9, 10)
    h = [max(t-cutoff, 0) for t in u]
    d = [b-a for a, b in zip(u, u[1:])]
    v = [b-a for a, b in zip(h, h[1:])]
    # Fill *all* zero increments with r_i=1, particularly the long chord.
    weights = [F(y, x) if x else 1 for x, y in zip(d, v)]
    gamma = sum(a*b for a, b in zip(weights, eps))/F(sum(weights))
    eta = F(sum(eps[:r]), r)
    assert abs(gamma-eta) <= F(2*n, r)
    # Exact least possible sum of w_i*d_i at the fixed sign sum.
    plus = eps.count(1)
    best = 2*sum(sorted(d)[:plus])-sum(d)
    slack = sum(a*b for a, b in zip(eps, d))-best
    score = sum(a*b for a, b in zip(eps, v))
    assert score <= slack + gamma*(h[-1]-h[0])
    assert score + eta*h[0] <= slack + h[-1]+F(2*n*h[0], r)


def variation(values):
    return sum(abs(b-a) for a, b in zip(values, values[1:]))


def test_clip(u, c, i, j, m, n):
    # Unit normal force.  m,n represent signed incoming and outgoing forces.
    v = [t-i*max(0, t-c)+j*max(0, c-t) for t in u]
    edge = m*(v[0]-u[0])-n*(v[-1]-u[-1])
    hi, lo = max(u[0], u[-1]), min(u[0], u[-1])
    assert edge+variation(u)-variation(v) >= 2*i*(max(u)-hi)+2*j*(lo-min(u))


def check_directions():
    d = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    for i, (x, y) in enumerate(d):
        a, b = d[(i+1) % 6]
        c, f = d[i-1]
        assert (a+c, b+f) == (x, y)
        for s, t in ((a, b), (c, f)):
            assert abs(x*t-y*s) == 1
            points = {(k*x+j*s, k*y+j*t) for j, k in product(range(24), repeat=2)}
            assert len(points) == 24**2


if __name__ == '__main__':
    rng = Random(148003)
    for _ in range(1800):
        chord(rng)
    count = 0
    for u in product(range(4), repeat=5):
        for c in range(min(u[0], u[-1]), max(u[0], u[-1])+1):
            for i, j, m, n in product((0, 1), (0, 1), (-1, 1), (-1, 1)):
                test_clip(u, c, i, j, m, n)
                count += 1
    check_directions()
    print('1800 chords,', count, 'clip checks and 12 lattice pairs OK')
