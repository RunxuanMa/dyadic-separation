"""Finite checks for ChannelReturn. No contact geometry or limits simulated."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


stats = Counter()


def crossing():
    # Distances are measured from R.  Test the open cone strictly.
    for cut in range(1, 18):
        for c1, c2 in combinations(range(1, 8*cut+1), 2):
            for slope1, slope2 in product((-1, 1), repeat=2):
                x1, y1 = c1-slope1*cut, c1+slope1*cut
                x2, y2 = c2-slope2*cut, c2+slope2*cut
                assert min(x1, y1, x2, y2) > -cut
                cross = min(abs(x1-y2), abs(x2-y1)) < 2*cut
                trigger = (4 if slope1 == slope2 else 2)*cut
                assert cross == (c2-c1 < trigger)
                if c2 <= 2*cut:
                    assert cross
                    stats["near pairs"] += 1
                if c2-c1 == trigger:
                    assert not cross
                    stats["strict boundaries"] += 1
                stats["distinct pairs"] += 1
        for c in range(1, 8*cut+1):
            assert abs((c-cut)-(c-cut)) < 2*cut
            stats["opposite slopes at one position"] += 1


def return_budget():
    rng = Random(8208)
    for _ in range(1500):
        d = rng.randint(1, 45)
        r = 2*d + rng.randint(1, 9)
        cut = r + rng.randint(1, 36)
        ratio = F(rng.randint(4, 1200), 12)  # G/alpha
        # Inward strip is common to all lines in one wing.
        area = F((r+2*cut-d)**2-(r+d)**2, 2)
        assert area == 2*(cut-d)*(r+cut)
        n = rng.randint(2, 8)
        jumps = [[F(rng.randint(0, 15), 32*n) for _ in range(11)] for _ in range(n)]
        step = F(2*d, 11)
        energy = area*step*sum(map(sum, jumps))
        cap = ratio*energy/((cut-d)*(r+cut))
        total = F(0)
        for line in jumps:
            height = min(1-2*max(line), 4*ratio*step*sum(a*a for a in line))
            assert 0 <= height < 1
            assert height <= 2*ratio*d*(1-height)**2
            bill = height/(1-height)
            assert bill <= 2*ratio*step*sum(line)
            total += bill
            stats["line bounds"] += 1
        assert total <= cap
        stats["joint bounds"] += 1
    # At fixed height at most four selected masses. Positions may
    # change with height. Remaining far mass is discounted by theta.
    for t in range(12):
        for wall, near, far in product(range(7), repeat=3):
            if wall+near+far > 6:
                continue
            theta = F(t, 12)
            for four in range(near+1):
                h = four+theta*far
                assert h <= theta*(6-wall)+(1-theta)*four
                assert (h-theta*(6-wall))/(4*(1-theta)) <= F(four, 4)
                stats["mass splits"] += 1
    assert (F(145, 1000)-F(25, 1000))/(4*(1-F(25, 1000))) == F(2, 65)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    crossing()
    return_budget()
    print(dict(stats))
