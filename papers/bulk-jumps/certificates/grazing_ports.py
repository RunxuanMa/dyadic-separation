"""Rational audits for GrazingPorts and VirialRemainder.

These check the finite inequalities, not existence or regularity of optimizers.
"""
from fractions import Fraction as F
from itertools import product


def port():
    # Slip nonpositive. Common load unrestricted, small imbalance with either sign.
    num = 0
    for left, right in product(range(-11, 12), repeat=2):
        if right > left:
            continue
        for p, q in product([0, 1, 2, 10, 10**8], repeat=2):
            assert q*right-p*left <= abs(q-p)*(max(right, 0)+max(-left, 0))
            num += 1
    print('signed port inequalities', num)


def step():
    # Unit vector with rational coordinates, loss of step count, including
    # end labels at opposite parities. Compare total chord loss to sum b^2.
    directions = [((500**2-u*u)/F(500**2+u*u), 1000*u/F(500**2+u*u))
                  for u in range(-5, 6)]
    assert all(a*a+b*b == 1 for a, b in directions)
    num = 0
    for edges in product(directions, repeat=3):
        x = sum(a for a, _ in edges)
        k = sum(b*b for _, b in edges)
        assert 0 <= 3-x <= k < F(1, 4)
        for twoN in range(-2, 10):
            if abs(x-F(twoN, 2)) < F(1, 4):
                assert twoN == 6 and x <= F(twoN, 2)
                num += 1
    print('integer endpoint checks', num)


def checkwork():
    # Sum over edges inside an arbitrary subset, cut term at the inside endpoint.
    z = ((0, 0), (F(3, 5), F(4, 5)), (1, 0), (2, 0), (0, 1), (2, 1))
    edges = [(0, 1, 11), (0, 2, 2), (2, 3, 31), (0, 4, 5), (3, 5, 6)]
    w = tuple((3*i-1, -i*i) for i in range(len(z)))

    def dot(i, j, k):
        return sum((b-a)*d for a, b, d in zip(z[i], z[j], w[k]))

    for inside in product((False, True), repeat=len(z)):
        cut = bulk = body = 0
        for i, j, f in edges:
            if inside[i]:
                body += f*dot(i, j, i)
            if inside[j]:
                body += f*dot(j, i, j)
            if inside[i] and inside[j]:
                bulk += f*(dot(i, j, j)-dot(i, j, i))
            elif inside[i]:
                cut += f*dot(i, j, i)
            elif inside[j]:
                cut += f*dot(j, i, j)
        assert bulk == cut-body
    print('signed work partitions', 2**len(z))


def powers():
    z0, z1 = F(1, 6), F(1, 32)
    zforce = lambda z: max(-F(1, 10)-2*z, -F(15, 16)+3*z)
    assert 1-z0+2*zforce(z0) <= -F(1, 30)
    for z in (z0, z1):
        assert zforce(z)+2*z <= -F(1, 10)
        assert zforce(z)+z < 0
    assert -F(1, 10)+2*z1 < 0
    # Safe lower bound on sqrt(3). Reserve 1/2000 of the whole virial for CD.
    s = F(173205, 100000)
    assert s*s < 3
    for g, bx, bp in [(F(51, 100), 60, 35), (F(1, 8), 520, 495)]:
        k = F(131, 100)*g
        low = (1-2*g/s)/k
        assert low > F(bx+(1 if bx == 60 else 2), 100)
        assert low-F(1, 2000)/k-F(1, 4) > F(bp, 100)
        print('grid', g, 'limiting lower bounds', float(low), float(low-F(1, 4)))


if __name__ == '__main__':
    port()
    step()
    checkwork()
    powers()
