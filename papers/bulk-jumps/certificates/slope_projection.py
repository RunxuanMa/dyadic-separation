"""Regression checks for SlopeProjection and ProjectedSections.

Use exact arithmetic also at the equality endpoints. Horizontal units
are rescaled in the projection test. Its identities hold for arbitrary
piecewise linear interpolants, without a contact hypothesis.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def powers():
    checked = 0
    u, w, U = Q(3, 16), Q(5, 8), Q(13, 16)
    for d in (Q(0), Q(1, 1000)):
        nu, zeta = Q(9, 16)+10*d, d/100
        for near, v in ((True, u), (True, zeta), (False, zeta), (False, Q(0))):
            B, A, T = zeta+2*v, -1+4*v, -1+6*v
            z = [-nu-3*v, -2+4*v, Q(-4)] if near else [-nu, Q(-2)]
            ex = [B-1+2*v, A, 4*v-Q(9, 10), 5*v-1, B-1+v, 2*A+v]
            for j in z:
                ex.extend([B+j, 6*v+j, 1-2*v+A+j, 1+B+A+j, 1+T+j,
                           Q(1, 2)+Q(3, 2)*B+j])
                if near and v == u:
                    assert j+Q(9, 8) <= -7*d
            for term in ex:
                assert term <= -3*d, (d, v, term)
                checked += 1
        A0, width = -1+4*u, Q(11, 20)
        H0 = Q(1, 4)-3*d
        num = max(w-H0, (1-H0)/2)
        assert num == Q(3, 8)+3*d
        assert max(w, (H0+1)/2) == Q(5, 8)
        for t in (2*u-nu, w-nu-Q(3, 20), w-2+Q(1, 5),
                  width-nu, width-Q(1), 2*(1-width)-Q(95, 100),
                  1-width+zeta-Q(4, 5), A0+(1-U)/2,
                  H0+A0, H0-U, w-U):
            assert t <= -2*d
            checked += 1
        for j, k in product([-nu-3*u, -2+4*u, Q(-4)], [Q(-1), Q(-4, 5)]):
            assert U+2*k < k/2
            for cost in (Q(0), w+k/2, (1+k)/2, (1+k+num)/3):
                assert j+cost-k <= -3*d
                checked += 1
    assert Q(9, 16)-Q(1, 9) == Q(65, 144)
    return checked


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def profile(rng, length, i):
    # Vertices on different columns. The integration interval starts
    # and ends strictly inside a segment. Unit steps subdivide segments.
    cuts = [-rng.randint(1, 4)]
    while cuts[-1] < length:
        cuts.append(cuts[-1]+rng.randint(2, 8))
    if cuts[-1] == length:
        cuts[-1] += 1
    slopes = [Q(rng.randint(-12, 12) if i % 6 else 0, 15)
              for _ in cuts[1:]]
    pieces = [(max(x, 0), min(y, length), z)
              for x, y, z in zip(cuts, cuts[1:], slopes) if y > 0]
    derivative = [z for x, y, z in pieces for _ in range(x, y)]
    assert len(derivative) == length
    return derivative, pieces


def step(w, v):
    c, norm = dot(w, v), dot(v, v)
    p = -c/(norm-c) if c < 0 else Q(0)
    if p:
        assert 0 < p < 1
    result = [(1-p)*x+p*y for x, y in zip(w, v)]
    assert dot(result, v) >= 0
    assert not p or dot(result, v) == 0
    assert dot(result, result)+p*p*norm == (1-p)**2*dot(w, w)
    return result, p


def mixtures():
    cases = 0
    for length, wide in product([5, 22, 57], [2, 500, 10**8]):
        # The same function read on both chains would have negative work.
        v = [Q(-wide)]*length
        w = [Q(1)]*length
        assert dot(v, w) < 0 and step(w, v)[0] == [0]*length
        assert step(w, [Q(0)]*length)[1] == 0
    rng = Random(847909)
    h = 17
    for n in (7, 13, 23):
        for trial in range(60):
            w, _ = profile(rng, n, 1)
            base_sq = dot(w, w)
            penalty = Q(0)
            mass = [Q(1)]
            assigned = []
            for i in range(1, h):
                v, pieces = profile(rng, n, i)
                w, p = step(w, v)
                mass = [(1-p)*t for t in mass]+[p]
                assert min(mass) >= 0 and sum(mass) == 1
                penalty += p*p*dot(v, v)
                assert dot(w, w)+penalty <= base_sq
                # Test the telescope in (8) with arbitrary nonnegative
                # rational inputs; its norm estimate was checked above.
                assigned.append(p)
                y = [Q(rng.randrange(3))]
                for dx in w:
                    y.append(y[-1]+dx)
                tau = rng.randrange(1, 10**7)
                excess = [Q(rng.randrange(16), 10) for _ in pieces]
                edge_work = sum((tau+e)*v0*(y[b]-y[a])
                                for (a, b, v0), e in zip(pieces, excess))
                rem = [e for (a, b, _), e in zip(pieces, excess)
                       for _ in range(a, b)]
                assert edge_work == tau*dot(v, w)+dot(w, [t*x for t, x in zip(rem, v)])
                assert min(edge_work, 0)**2 <= max(rem)**2*dot(v, v)*base_sq
                cases += 1
            assigned.append(Q(1))
            # Both signs in the one-sided comparison. Use actual maxima.
            B = [rng.randrange(1, 300) for _ in range(h+1)]
            V = [[Q(rng.randrange(-B[i], B[i]+1)) for _ in range(n)]
                 for i in range(h+1)]
            mix, norm = V[0], B[0]
            paid = loss = Q(0)
            for p, v, b in zip(assigned, V[1:], B[1:]):
                nxt = [(1-p)*x+p*z for x, z in zip(mix, v)]
                loss += max([0]+[x-z for x, z in zip(mix, nxt)])
                paid += p*(norm+b)
                mix, norm = nxt, (1-p)*norm+p*b
            assert loss <= paid
            assert paid == B[0]-B[-1]+2*dot(assigned, B[1:])
    return cases


if __name__ == "__main__":
    print(powers(), "powers,", mixtures(), "exact slope and clipped-edge tests")
