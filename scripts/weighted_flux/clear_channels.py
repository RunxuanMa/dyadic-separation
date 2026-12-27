"""Integer and rational checks for the proof in ClearChannels.md."""

from fractions import Fraction as F
from itertools import product
from math import isqrt

from channels import pell


def margins():
    scale = 10**35
    low = isqrt(3*scale**2)
    assert low**2 < 3*scale**2 < (low+1)**2
    assert F(low, scale) + 3*(1-F(scale, low))/2 > F(236, 100)
    assert 3*F(118, 100)**2/4 > F(1021, 1000)**2
    assert F(1012, 1000) > 2*F(504, 1000)
    assert F(1015-1012, 1000) > 10*F(1, 10**5)
    assert F(22, 100)**2 * 3 > F(36, 100)**2

    for l in range(1, 17):
        q, p = pell(l)
        assert p % 2 == q % 2 == 1
        j = 3*(q-p)//2
        assert 0 < j < q and j*p+1 == q*((3*p-q)//2)
        # Lower bound on the two possible ratios in (5).
        upper = F(2, 3*(p+F(q*scale, low+1)))
        assert 0 < q*upper < F(58, 100)
        assert min(2/(q*upper), 1/(q*upper)+F(j, q)) > F(236, 100)
        if l <= 4:
            for i in range(1, q):
                top = (i*p+q-1)//q
                assert (top-F(i*scale, low))/upper > F(236, 100)
    print("Checked long gaps, the unique residue and normal clearances.")


def check_cuts(k):
    twice = 2*isqrt(3*k*k//4)
    assert k % 2 == 0
    records = 0
    for j, xi, b in product([k//3, k//3+1], (-1, 1), (-1, 1)):
        assert 32*k <= 100*j <= 36*k
        T = k-j if xi > 0 else j
        parity = T % 2
        choices = [a for a in range(k//100, 12*k//1000+1)
                   if a % 2 == parity and a*100 >= k]
        steps = [t for t in range(3*k//1000, 4*k//1000+1)
                 if t % 2 == 0 and t*1000 >= 3*k]
        assert choices and steps
        hits = set()
        for a in choices:
            if parity:
                for t in steps:
                    # Position after the first and part of the second blocks.
                    hits.add((b*(T-a-t), j+xi*(T-a+t)))
        if parity:
            assert len(hits) == len(choices)*len(steps)
        middle2 = set()
        for a in choices:
            middle3 = set()
            for c in choices:
                lengths = T-a, a+c, a+parity, T-a-c-parity
                assert all(v > 0 and v % 2 == 0 for v in lengths)
                t = steps[len(steps)//2]
                path = [(b, T-a)]
                if parity:
                    path.extend([(-b, t), (-2*b, 0), (-b, a+c-t)])
                else:
                    path.append((-b, a+c))
                path.extend([(b, a+parity), (-b, T-a-c-parity)])
                x, y = j % 2, j
                for i, (sign, count) in enumerate(path):
                    if i:
                        assert y % 2 == j % 2
                        assert 5*k <= 1000*abs(y-(j+xi*T)) <= 30*k
                    if i == 1:
                        middle2.add(x+b*xi*y)
                    if i == len(path)-2:
                        middle3.add(x-b*xi*y)
                    x += sign*max(count, 1)
                    y += xi*count
                    assert (x+y) % 2 == 0
                assert x == j % 2 and y == j+2*xi*T
                records += 1
            assert len(middle3) == len(choices)
        assert len(middle2) == len(choices)
    assert F(15, 100) < F(k-2*(k//3+1), twice) < F(22, 100)
    return records


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    margins()
    total = sum(check_cuts(k) for k in (4096, 8194, 16876))
    print("Checked", total, "traversals and the two independent cut parameters.")
