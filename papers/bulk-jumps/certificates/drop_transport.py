"""Integer checks of the drop transport bound, both bottom phases.

The mesh sampler works column by column with integer P,Q.  Each
realization is checked anew on the original triangular steps. The
truncation test also exhausts a larger local class (no contact tables).
"""
from collections import Counter
from random import Random

rng = Random(20270102)
stats = Counter()


def positive(x):
    return max(0, x)


def local(n):
    # Set old Q at time j-1 to 0, old P at time j-1 to u.
    for u in range(n+1):
        for q in range(-n, n+1):
            for large_q in range(n+1):
                for v in range(n+1):
                    for extra in (0, 1, 5):
                        before = u+q+extra  # new p_{j-1}
                        after = max(u, q+v)
                        e = positive(large_q+v-u)
                        t = positive(large_q-q)
                        incoming = positive(u-before)
                        assert incoming <= t
                        supply = min(e, t)
                        for cutoff in sorted({0, e, t, incoming, supply,
                                             positive(after-before)}):
                            assert positive(after-before-cutoff) <= (
                                positive(incoming-cutoff)
                                + positive(e-cutoff)-positive(supply-cutoff))
                            stats["local hinge tests"] += 1


def mesh(bottom, phase):
    # A site on r,k has x=r-k. Each q gain can consume an arbitrary
    # fraction of the available surplus unless the previous cell on r
    # was forced by strict horizontal growth.
    p, q = {}, {}
    last = phase+2*(len(bottom)-1)
    for idx, z in enumerate(bottom):
        r = phase+2*idx
        p[r, 0] = q[r, 0] = z
        forced = False
        for k in range(1, r):
            h = p[r-2, k]-q[r-2, k] if k < r-1 else 0
            floor = q[r, k-1]
            available = positive(p[r-2, k-1]-floor-h)
            ix = rng.randrange(5)
            paid = (0 if forced or ix < 2 else available if ix == 2
                    else rng.randint(0, available))
            q[r, k] = floor+paid
            p[r, k] = max(p[r-2, k-1], q[r, k]+h)
            forced = paid < available
            stats["partial releases"] += 0 < paid < available
        if r:
            p[r, r] = q[r, r] = q[r, r-1]

    drops = []
    for r in range(phase, last+1, 2):
        if r > phase:
            drops.append(positive(p[r-2, 0]-p[r, 0]))
        e = []
        total = 0
        for k in range(1, r+1):
            height = p[r, k]-q[r, k]
            assert height >= 0 and q[r, k] >= q[r, k-1]
            if k == r:
                assert not height and q[r, k] == q[r, k-1]
            else:
                h = p[r-2, k]-q[r-2, k] if k < r-1 else 0
                assert height >= h
                assert p[r, k] >= p[r-2, k-1]
                assert min(p[r, k]-p[r-2, k-1], q[r, k]-q[r, k-1]) == 0
                if height > h:
                    assert p[r, k] == p[r-2, k-1] and q[r, k] == q[r, k+1]
            diff = p[r, k]-p[r, k-1]
            total += abs(diff) + q[r, k]-q[r, k-1]
            e.append(positive(diff))
            if 2*k > r-phase:
                assert diff <= 0
                stats["wall cone sites"] += 1
            elif 2*k == r-phase and diff > 0:
                stats["increments at the cone edge"] += 1

        assert total <= 2*sum(drops)
        lhs = rhs = 0
        for a, b in zip(sorted(e, reverse=True),
                        sorted(drops, reverse=True)+[0]*len(e)):
            lhs += a
            rhs += b
            assert lhs <= rhs
            stats["partial sums"] += 1
        for z in set(e+drops+[0]):
            assert sum(positive(a-z) for a in e) <= sum(positive(a-z) for a in drops)
            stats["column hinge tests"] += 1
        stats["increases split"] += (sum(a > 0 for a in e) >
                                      sum(a > 0 for a in drops))
    stats["meshes"] += 1


if __name__ == "__main__":
    local(10)
    for phase in (0, 1):
        for n in (4, 8, 13, 23):
            for trial in range(120):
                if trial % 5 == 0:
                    data = [10]+[-10]*(n-1)
                elif trial % 5 == 1:
                    data = list(range(n, 0, -1))
                else:
                    data = [rng.randrange(-32, 33) for k in range(n)]
                mesh(data, phase)
    assert min(stats.values()) > 0
    print(dict(stats))
