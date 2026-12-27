"""Exact checks of the alternating cuts, with no floating point operations."""
from bisect import bisect_right
from fractions import Fraction as F
from math import isqrt
from channels import pell

if not __debug__:
    raise SystemExit("Run without -O.")


def inequalities():
    # All lengths in units of D.
    assert 4 * 44 < 2 * 89 and 2 * 442 < 890
    assert 3*117**2 > 4*101**2 and 3*115**2 > 4*99**2
    assert 3*(115-50)**2 > 4*56**2 and -115+52+50 == -13
    assert 2*118 == 236
    assert F(1, 2) + F(118, 100) < F(236, 100)
    scale = 10**30
    root = isqrt(3*scale**2)
    for index in range(1, 7):
        q, p = pell(index)
        assert (2*p-2*q-p*q) % 2
        upper = F(p) - F(q*scale, root+1)
        assert upper > 0
        for j in range(1, q):
            ilow = j*scale//(root+1)
            assert ilow == j*scale//root
            assert F(j*scale, root+1)-ilow > F(136, 100)*upper
            assert 1+ilow-F(j*scale, root) > F(236, 100)*upper
    print("Checked interval lengths and margins for the first six nontrivial even records.")


class Cuts:
    def __init__(self, index, gap):
        q, p = pell(index)
        m, h = pell(index+gap)
        M, k = 2*m, 2*h
        b = p*M-q*k
        assert b > 0 and (M-k+b) % 4 == 0
        self.M, self.k, self.b = M, k, b
        self.p, self.q = p, q
        self.c = 2*p-2*q-p*q
        # Evaluate the floor sum at one integer argument, then use a
        # sorted list of all the positions at which it increases.
        jumps = [(M+b-k)//2+k*i for i in range(q)]
        self.initial = sum((-t)//M for t in jumps)
        self.ends = sorted(t % M for t in jumps if t % M != 0)
        assert all(t % 2 == 0 for t in jumps)
        assert len(set(t % M for t in jumps)) == q
        corners = sorted(t % M for t in jumps)
        for x, y in zip(corners, corners[1:] + [corners[0]+M]):
            assert 100*(y-x) > 136*b
        self.tab = [self.initial+bisect_right(self.ends, t) for t in range(M)]

    def index(self, i, j, inclined):
        M, k, b = self.M, self.k, self.b
        slab, rem = divmod(j-k//2, k)
        if inclined and min(rem, k-rem) < k//4:
            dy = rem if rem < k//2 else rem-k
            t = (i-dy) % M-M//2
            if 2*abs(t) < b:
                side = dy*(M*M+k*k)+k*k*t
                assert side
                slab += int(side > 0)-int(dy >= 0)
        a, t = divmod(i-j+slab*k, M)
        return self.tab[t]+self.q*a-self.p*slab

    def four(self, r, xi):
        # Four times P of the integer r.
        return 2*r-self.c+(xi if r % 2 == 0 else -xi)


def grid(index, gap):
    cuts = Cuts(index, gap)
    M, k, b, q, p = cuts.M, cuts.k, cuts.b, cuts.q, cuts.p
    # A radius .48 D suffices for the inclined cut on these grids.
    assert (50*M)**2 < 48**2*(M*M+k*k)
    old = {}
    sites = edges = changes = 0
    both = [0, 0]
    for j in range(k+1):
        row = {}
        for i in range(1-j % 2, M+1, 2):
            if 10000*(((i-M//2)*k)**2+((j-k//2)*M)**2) <= (48*b*k)**2:
                continue
            a = cuts.index(i, j, True)
            c = cuts.index(i, -j, True)
            changes += int(a != cuts.index(i, j, False) or c != cuts.index(i, -j, False))
            assert cuts.index(-i, -j, True) == cuts.c-a
            assert cuts.index(-i, j, True) == cuts.c-c
            for xi in (-1, 1):
                x, y = cuts.four(a, xi), cuts.four(c, xi)
                assert cuts.four(cuts.c-a, xi) == -x
                if i == 0 or i == M:
                    assert x+y == 4*q*(i//M)
                if j == 0 or j == k:
                    assert x-y == -4*p*(j//k)
            sites += 1
            if i-2 in row:
                s, t = row[i-2]
                assert s <= a and t <= c
                edges += 1
            if i-1 in old:
                s, t = old[i-1]
                assert s == a and c-t in (0, 1)
                if t != c:
                    both[t % 2] += 1
                edges += 1
            if i+1 in old:
                s, t = old[i+1]
                assert c == t and s-a in (0, 1)
                if s != a:
                    both[a % 2] += 1
                edges += 1
            row[i] = a, c
        old = row
    assert (changes > 0 if b >= 60 else changes == 0) and min(both) > 0
    print(f"q={q}, M={M}, k={k}, sites={sites:,}, edges={edges:,}, "
          f"inclination changes {changes} sites, tilted counts {both}.")


def paired(index, gap):
    cuts = Cuts(index, gap)
    M, k, b, q, p = cuts.M, cuts.k, cuts.b, cuts.q, cuts.p
    good = []
    for t in range(117*b//100, 119*b//100+1):
        for j in (1, 2):
            i = (M-k)//2+t
            if (i+j) % 2 == 0 or not 0 < i-b < i < M:
                continue
            offsets = [(t-sign*j+u*k) % M for sign in (-1, 1) for u in range(q)]
            if 100*min(min(x, M-x) for x in offsets) > 117*b:
                good.append((i, j))
    assert good
    for sign in (-1, 1):
        i, j = good[len(good)//2]
        def pair(x, y):
            return cuts.index(x, sign*y, False), cuts.index(x, -sign*y, False)
        start = fixed, last = pair(i, j)
        jumps = [0, 0]
        for rep in (1, 2):
            for r in range(1, q*k+1):
                a, c = pair(i+r, j+sign*r)
                assert a == fixed and c-last in (0, 1)
                if c != last:
                    for xi in (-1, 1):
                        gain = cuts.four(c, xi)-cuts.four(last, xi)
                        assert gain in (0, 4)
                        jumps[(1+xi)//2] += gain//4
                last = c
            i += q*k
            j += sign*q*k
            for r in range(2, b+1, 2):
                assert pair(i+r, j) == (fixed, last)
            i += b
        assert last == start[1]+4*p*q
        assert jumps == [2*p*q]*2
    print(f"q={q}, M={M}, k={k}, {4*q*k:,} diagonal edges in the pair, "
          f"{4*p*q} index steps, {2*p*q} large steps per repeated path.")


if __name__ == "__main__":
    inequalities()
    for idx, distance in ((1, 4), (2, 3), (3, 2)):
        grid(idx, distance)
    for idx, distance in ((1, 6), (2, 5), (3, 4)):
        paired(idx, distance)
