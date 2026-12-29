"""Independent finite checks for SupportBand and PrescribedLoad.

Uses exact arithmetic. Toy cost lists test signs and endpoints of the
tilted comparison. They make no claim about geometric realizability.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product


def tilted_profiles():
    # Last feasible low-loss energy is e=6. Minima can occur exactly
    # at e. Test the effect of passing to an earlier index, subtracting
    # a common Delta from the test energy and using a right trace.
    cases = tied = endpoint = 0
    for vals in combinations_with_replacement(range(6), 7):
        for q in [F(1, 3), F(1, 2), F(2, 3), F(1), F(3, 2), F(2), F(4)]:
            cost = [z+q*(6-i) for i, z in enumerate(vals)]
            b = min(cost)
            opt = [i for i, c in enumerate(cost) if c == b]
            tied += int(len(opt) > 1)
            endpoint += int(6 in opt)
            for i in opt:
                assert 0 <= 6-i <= b/q
                for t in [F(-1, 8), F(0), F(1, 8)]:
                    # Delta=1, target gate e'=6+t. The last fast
                    # transition leaves slack > Delta/4 in the model.
                    right = vals[i]-F(1, 3)
                    trial = right+q*((6+t)-(i-1))
                    assert trial-b == q*(1+t)-F(1, 3)
                    assert trial <= b+q*F(9, 8)
                    assert right == vals[i]+trial-b-q*(1+t)
                    cases += 1
    assert tied and endpoint
    print(f"{cases} tilted comparisons, {tied} ties, {endpoint} gate optima")


def block_test():
    # epsilon=1, C=7. Include both upward steps and reversals.
    # Require all comparisons, not only adjacent ones.
    count = 0
    for h in product(range(8), repeat=6):
        if any(max(h[:i])-h[i] > 1 for i in range(1, len(h))):
            continue
        jumps = [i for i in range(1, len(h)) if h[i]-h[i-1] > 3]
        assert all(h[t]-h[s] > 2 for s, t in zip(jumps, jumps[1:]))
        assert len(jumps) <= 1+7//2
        count += 1
    fail = [0, 4, 3, 2, 1, 0]*6
    assert all(x-y <= 1 for x, y in zip(fail, fail[1:]))
    assert sum(y-x > 3 for x, y in zip(fail, fail[1:])) > 1+4//2
    print(f"{count} ordered blocks and a failure of adjacent control alone")


def gap_masks():
    # Ray arguments in units pi/6. The open pair has midpoint 2*h+1.
    # Check which missing pairs can occur without an allowed improving ray.
    def angular_distance(x, y):
        return min((x-y) % 12, (y-x) % 12)
    count = 0
    transfers = set()
    for mask in product((0, 1), repeat=6):
        missing = [h for h in range(3) if not mask[h] and not mask[h+1]]
        if not missing:
            continue
        if any(not mask[(h-1) % 6] or not mask[h+2] for h in missing):
            continue
        assert len(missing) == 1
        h = missing[0]
        for j in range(6):
            if not mask[j]:
                continue
            dist = angular_distance(2*h+1, 2*j)
            if j in [(h-1) % 6, h+2]:
                assert dist == 3
                for k in range(3):
                    if (j+3) % 6 in [(k+3) % 6, (k+4) % 6]:
                        transfers.add((h, k))
            else:
                assert dist == 5
        count += 1
    assert transfers == {(h, k) for h in range(3) for k in range(3) if h != k}
    print(f"{count} admissible missing-pair masks, {len(transfers)} oriented transfers")


def exponents():
    r0, r1 = F(1651, 10000), F(1655, 10000)
    kappa, gamma = F(166, 1000), F(1665, 10000)
    zeta = (gamma-kappa)/2
    eta = min(F(1, 1000), (1-6*gamma)/10, (gamma-zeta-kappa)/10)/2
    assert F(165, 1000) < r0 < r1 < kappa < gamma < F(1, 6)
    for h in [gamma-zeta, gamma]:
        assert 1-6*h > eta and F(484, 1000)+3*h < 1
        assert h > kappa+2*eta and F(22, 100)-F(24, 1000) > h
    assert zeta-gamma+kappa <= -zeta/2 and -zeta+2*zeta/8 < -zeta/2
    assert 4-2 > 1+r1 and 3-2 > r1
    assert 2*r1 < F(1, 3) and (3+r1)/2 < F(19, 12)
    print("strict exponent margins verified")


if __name__ == "__main__":
    tilted_profiles()
    block_test()
    gap_masks()
    exponents()
