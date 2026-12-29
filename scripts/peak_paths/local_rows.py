"""Exact small checks for LocalRows. No packing data are assumed."""

from fractions import Fraction as F
from itertools import product
from random import Random

assert __debug__


def balance():
    rng = Random(83)
    checks = 0
    for m in range(1, 13):
        for _ in range(96):
            coeff = F(rng.randint(9, 24), 14)
            h = [F(rng.randint(-100, 100), 80) for _ in range(m+1)]
            a = F(rng.randint(30, 150), 67)
            v = [F(0)]+[F(rng.randint(1, 20), 20) for _ in range(m)]+[F(0)]
            diff = [y-x for x, y in zip(v, v[1:])]
            slack = [F(rng.randint(0, 2), 48) for _ in h]
            remain = max(v)
            s = []
            for val in slack:
                s.append(min(remain, val))
                remain -= s[-1]
            b = [d*d+(2*t-a)*d+p for d, t, p in zip(diff, h, s)]
            mean = sum(b)/len(b)
            w = [F(0)]
            for val in b:
                w.append(w[-1]+coeff*(mean-val)/2)
            assert w[-1] == 0
            total = F(0)
            for i, (t, d) in enumerate(zip(h, diff)):
                u = (t+d-a/2)**2-(t-a/2)**2
                assert u+2*(w[i+1]-w[i])/coeff+s[i] == mean
                total += u
                checks += 1
            assert total+min(max(v), sum(slack)) == len(b)*mean
            z = max(v)
            j = [z]+[F(0)]*(m-1)+[-z]
            assert sum((t+d)**2-t*t for t, d in zip(h, j)) == 2*z*(z-h[-1]+h[0])
    return checks


def allows(x, u, scale):
    m = len(x)-2
    for a in range(1, m+1):
        room = scale
        for b in range(a, m+1):
            room = min(room, u[b]-x[b])
            if room < 0 or room > max(0, x[a-1]-x[a]+x[b+1]-x[b]):
                return False
    return True


def terminal():
    scale = 4
    tests = keep = dips = 0
    for m in range(1, 9):
        for row in product(range(scale+1), repeat=m):
            x = (0,)+row+(scale,)
            # Necessary lower bound for U, allowing arbitrary binary successors.
            u = tuple(scale if v else 0 for v in x)
            tests += 1
            if not allows(x, u, scale):
                continue
            keep += 1
            num = sum((a-b)**2 for a, b in zip(x, x[1:]))-scale**2
            right = scale**2*sum(a == scale and b == 0 for a, b in zip(x, x[1:]))
            i = 1
            while i <= m:
                v = x[i]
                if 0 < v < scale:
                    assert x[i-1] == scale
                    i += int(x[i+1] == v)
                    assert x[i+1] == scale
                    right += (scale-v)**2
                    dips += 1
                i += 1
            assert num == 2*right
    return tests, keep, dips


def example():
    s = 1000
    for v in range(1, s):
        rows = [(0, 0, 0, s), (0, v, 0, s), (0, s, v, s), (0, s, s, s)]
        for x, y in zip(rows, rows[1:]):
            u = tuple(min(a, b) for a, b in zip(y, y[1:]))
            assert allows(x, u, s)
    return s-1


if __name__ == "__main__":
    print("balanced edges", balance())
    print("terminal rows, surviving, dips", terminal())
    print("two-column examples", example())
