"""Rational sign, interpolation, and endpoint checks for the two chord papers.

These tests use synthetic data. They do not certify measure limits or the
existence of a particular optimal packing.
"""
from fractions import Fraction as Q
from random import Random


def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a, b in zip(x, y))


def diff(seq):
    return [y-x for x, y in zip(seq, seq[1:])]


def blend(z, chosen):
    values = []
    for a, b in zip(chosen, chosen[1:]):
        values.extend(Q((b-i)*z[a]+(i-a)*z[b], b-a) for i in range(a, b))
    return values + [Q(z[chosen[-1]])]


def instance(rng, rows):
    # A unit volume of normal paths. Slants in each internal gap have
    # arbitrary signs. The signed angular flux derivative determines the
    # horizontal change in the nonnegative row forces.
    n = 9
    chosen = [0] + [i for i in range(1, rows-1) if rng.randrange(3) == 0] + [rows-1]
    angular = [[rng.choice((-1, 1)) for _ in range(rows+1)] for _ in range(n)]
    mu = [Q(sum(a), n) for a in zip(*angular)]
    dw = [-x for x in diff(mu)]
    loads = [Q(rng.randint(2, 14), 5) for i in range(rows)]
    wall = [Q(rng.randint(0, 3)) if i % 2 == 0 else Q(0) for i in range(rows)]
    marks = [Q(rng.randint(-9, 9)) for i in range(rows)]
    z = blend(marks, chosen)
    dz = blend([Q(rng.randint(-5, 5)) for i in range(rows)], chosen)
    # Read off the variation of the weighted moment in the two ways.
    for c in (None, -1, 0, 1, 4):
        u = z if c is None else [max(0, x-c) for x in z]
        val = dot(dw, u)
        alt = mu[0]*u[0]-mu[-1]*u[-1] + Q(sum(dot(s[1:-1], diff(u)) for s in angular), n)
        assert val == alt
    dh = [Q(rng.randint(0, 8), 5) for _ in range(n)]
    p = sum(dh)/(2*n)
    vin = [Q(rng.randint(-7, 7)) for _ in range(n)]
    vout = [Q(rng.randint(-7, 7)) for _ in range(n)]
    true_dx = p+Q(sum(vin)-sum(vout), n)+mu[0]*z[0]-mu[-1]*z[-1]
    a_dx = dot(dw, z)+dot(wall, z)+dot(loads, dz)
    slack = sum(hi-lo-h+dot(e[1:-1], diff(z))
                for hi, lo, h, e in zip(vout, vin, dh, angular))/n
    assert true_dx-a_dx == -p-slack-dot(loads, dz)-dot(wall, z)
    # A signed first moment can be used even with uncaptured mass.
    c = rng.randint(0, 6)
    gap = sum(a*abs(z[j]-c) for j, a in enumerate(loads) if j in chosen)
    psi = sum(a*max(0, v-c) for a, v in zip(loads, z))
    assert gap <= sum(loads)*c-dot(loads, z)+2*psi
    # A single signed-moment error does not control marked TV distance.
    assert sum((2, -2)) == sum((0, 0)) and max((2, -2)) > max((0, 0))


def buffers(rng, n, width):
    # Long port rows have even index; use the actual index in interpolation.
    m = 204
    e = [Q(rng.randint(0, 25)) for _ in range(m+1)]
    seeds = set(rng.sample(range(1, m), n)) | {0, m}
    chosen = set(seeds)
    for a in seeds:
        for step in (-1, 1):
            if not 0 <= a+step*width <= m:
                dest = 0 if step < 0 else m
            else:
                dest = min((a+i*step for i in range(1, width+1) if (a+i*step) % 2 == 0),
                           key=e.__getitem__)
            chosen.update(range(min(a, dest), max(a, dest)+1))
    order = sorted(chosen)
    fee = 0
    for a, b in zip(order, order[1:]):
        if b == a+1:
            continue
        assert a % 2 == b % 2 == 0
        assert e[a]*(width//2) <= sum(e) and e[b]*(width//2) <= sum(e)
        fee += e[a]+e[b]
    assert fee <= 2*len(seeds)*sum(e)/(width//2)


if __name__ == "__main__":
    rng = Random(9722)
    for i in range(900):
        instance(rng, rng.randrange(2, 23))
        buffers(rng, rng.randrange(1, 9), rng.randrange(4, 51))
    print(i+1, "checks of angular signs, residual, mixed loads and long buffers OK")
