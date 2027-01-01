"""Exact local and finite-lattice checks of WingSorting (5)-(9).

U = 2u, P = v+u, Q = v-u.  In the first check we enumerate the
incoming projections with arbitrary admissible diagonal slacks. In
the second we construct whole reduced wedges using a left-to-right
pass, followed by minimization of heights in the lower half.
"""
from collections import Counter
from random import Random

rng = Random(198501)
count = Counter()


def verify_pair(w, e, s, n):
    a, b, d = w-s, n-w, e-w
    assert 0 <= d <= max(0, b-a)
    assert sorted((a+d, b-d))[1] <= max(a, b)
    assert abs(a+d)+abs(b-d) <= abs(a)+abs(b)
    assert a*a+b*b-(a+d)**2-(b-d)**2 == 2*d*(b-a-d)


def local(limit):
    for w in range(limit+1):
        # P_W=w,Q_W=0 fixes the translation.
        for s in range(limit+1):
            for n in range(limit+1):
                for ds in range(limit+1):
                    for dn in range(limit+1):
                        ps, qn = s-ds, w+dn-n
                        e = max(w, ps-qn)
                        verify_pair(w, e, s, n)
                        count["diamonds"] += 1
                        if e > w:
                            count["strict growth"] += 1
                            assert e-w == s+n-2*w-ds-dn
                            count["partial mixing"] += (ds+dn > 0)


def wedge(size, increasing):
    # t=0 is the lower edge. Points are indexed by (x,t), x+t even.
    # A minimal, unsorted upper value of Q will be chosen later on the fly.
    p, q = {}, {}
    bottom = [rng.randrange(-18, 19) for _ in range(size//2+1)]
    if increasing:
        bottom.sort()
    for x in range(0, size+1, 2):
        p[x, 0] = q[x, 0] = bottom[x//2]
    # Pick a wall that will not obstruct even a large last bottom value.
    # This constructs random (6)-equality tests using a fictitious large
    # upper edge. It is NOT an existence assumption on an optimizer.
    for t in range(2, size+1, 2):
        p[0, t] = q[0, t] = rng.randrange(20, 50)
    for x in range(1, size):
        for t in range(1 if x % 2 else 2, size-x+1, 2):
            ps, qn = p[x-1, t-1], q[x-1, t+1]
            w = p[x-2, t]-q[x-2, t] if x >= 2 else 0
            u = max(w, ps-qn)
            p[x, t] = rng.randint(ps, qn+u)
            q[x, t] = p[x, t]-u
    # The current data obey all left and right inequalities, including
    # Q from the lower edge only when q[x,1] >= q[x+1,0].  To obtain
    # lower-edge tightness we use only surviving meshes, and iterate
    # left-saturation and downward height relaxation to a joint fixed point.
    if any(q[x, 1] < q[x+1, 0] for x in range(1, size, 2)):
        return
    sites = [(x, t) for x in range(size+1) for t in range(1, size-x+1)
             if (x+t) % 2 == 0]
    while True:
        last = dict(p), dict(q)
        for x, t in sites:
            if x == 0:
                continue
            w = p[x-2, t]-q[x-2, t] if x >= 2 else 0
            ps, qn = p[x-1, t-1], q[x-1, t+1]
            new = max(w, ps-qn)
            new_p = max(ps, q[x, t]+new)
            assert new_p <= p[x, t] and new_p-new <= qn
            p[x, t], q[x, t] = new_p, new_p-new
        for x, t in sorted(sites, key=lambda point: point[1]):
            u = p[x, t]-q[x, t]
            new_p = q[x+1, t-1]+u
            if x:
                new_p = max(new_p, p[x-1, t-1])
            assert new_p <= p[x, t]
            p[x, t], q[x, t] = new_p, new_p-u
        if last == (p, q):
            break

    def u(x, t):
        return p[x, t]-q[x, t]

    for x, t in sites:
        assert u(x, t) >= 0 and q[x, t] >= q[x+1, t-1]
        if x:
            assert p[x, t] >= p[x-1, t-1]
            assert q[x, t] <= q[x-1, t+1]
            w = u(x-2, t) if x >= 2 else 0
            assert u(x, t) >= w
            if u(x, t) > w:
                assert p[x, t] == p[x-1, t-1] and q[x, t] == q[x-1, t+1]
                if t == 1:
                    assert u(x, t) <= bottom[(x-1)//2]-bottom[(x+1)//2]
            if x >= 2:
                verify_pair(w, u(x, t), u(x-1, t-1), u(x-1, t+1))
        if increasing:
            assert not u(x, t) and p[x, t] == bottom[(x+t)//2]
    count["whole lower wedges"] += 1
    count["nondecreasing lower edge"] += increasing
    count["nonzero displacement"] += any(u(*z) for z in sites)


if __name__ == "__main__":
    local(12)
    for n in (4, 6, 8, 12, 20):
        for i in range(1800):
            wedge(n, i % 3 == 0)
    assert min(count.values()) > 0
    print(dict(count))
