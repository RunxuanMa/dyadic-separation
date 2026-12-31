"""Check the row cuts, reversal signs, triangle and relay factors over integers."""
from itertools import product
from fractions import Fraction as F
from random import Random


def triangles():
    # v_L=0. The horizontal step can have either sign.
    # Only the averaged inequality drops the linear term in d.
    count = 0
    for dul, dur, duA, d, slack in product(range(-5, 6), range(-5, 6),
                                           range(-6, 7), range(-9, 10), range(3)):
        h = max(dul-duA, d-dur+duA) + slack
        assert abs(d) <= 2*h-d-dul+dur+abs(2*duA-dul-dur)
        count += 1
    return count


def paths():
    # D no smaller than J-d. Compare the worst H of (5) with this minimum.
    count = 0
    for n in range(1, 7):
        for lo, *u, hi in product(range(4), repeat=n+2):
            t = sum(abs(x-y) for x, y in zip(u, u[1:]))
            excess = t+abs(lo-hi)-abs(lo-u[0])-abs(hi-u[-1])
            assert excess <= 2*sum(abs(x-hi) for x in u[:-1])
            assert excess <= 2*sum(abs(x-lo) for x in u[1:])
            count += 1
    return count


def cut():
    # Accounting on a row with variable horizontal load, including free ends.
    rng = Random(7751)
    for _ in range(3000):
        n = rng.randrange(2, 90)
        u = [rng.randrange(-5, 7)]
        c = [rng.randrange(7)]
        q = [0]
        for i in range(n):
            q.append(rng.randrange(6))
            u.append(u[-1]-rng.randrange(4) if q[-1] else rng.randrange(-5, 7))
            c.append(c[-1]+rng.randrange(3))
        q.append(0)
        # m_in - m_out = q_right - q_left (units beta=1).
        z = [a-b for a, b in zip(u, c)]
        p = [q[i+1]*(u[i]-u[i+1]) for i in range(n)]
        t = [q[i+1]*(c[i+1]-c[i]) for i in range(n)]
        d = [(q[i+1]-q[i])*z[i] for i in range(n+1)]
        k = rng.randrange(1, n+1)
        assert sum(d[:k]) == sum(p[:k-1])+sum(t[:k-1])+q[k]*z[k-1]
        assert sum(d[k:]) == sum(p[k:])+sum(t[k:])-q[k]*z[k]
        assert all(v >= 0 for v in p+t)


def coefficients():
    # beta=mg/sqrt(3), the seam length bound is 2sqrt(3)R.
    for i in range(1, 15):
        r = F(i, 5000)
        assert 4*(1/(8*r))*2*r == 1
        assert 4*F(1, 2)*(F(1, 2)-r) < 1
    # Absolute variation can be arbitrarily close to four times height growth.
    for n in range(2, 101):
        jumps = [1]*(n-1)+[1-n]
        drift = F(-1, 2)
        h = sum(abs(d+2*drift) for d in jumps)/2
        assert sum(abs(d) for d in jumps) == 4*h*(1-F(1, n))


if __name__ == "__main__":
    cut()
    coefficients()
    print("3000 cuts and constants OK", triangles(), "triangles", paths(), "relay paths")
