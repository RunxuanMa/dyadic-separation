"""Integer checks for the 120-point strip and corner comparison."""
from collections import Counter
from fractions import Fraction
from math import isqrt, lcm
from itertools import product
from check_j120_projection import trial

assert __debug__
# First entry corresponds to the first point in one corner.
R = (0, 707, 999, 1414, 1850, 1990, 2340, 2340,
     2526, 2737, 2938, 3130, 3314, 3491, 3663)
C = (0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16,
     18, 20, 21, 22, 24, 26, 27, 28, 30)
D = 64
B = lcm(29000, 40000, D)
Q = 10**6


def strips():
    # Independent enumeration by suffix. Multiplicities beyond three
    # can be reduced to three without creating a forbidden word.
    state = {("", 0): 0}
    for j in range(1, 22):
        new = {}
        for (tail, runs), cost in state.items():
            for c in "123":
                w = tail+c
                if w.endswith(("11111", "1121", "1211")):
                    continue
                g = runs+int(w.endswith("111") and not w.endswith("1111"))
                if g > 1:
                    continue
                key = w[-4:], g
                new[key] = min(new.get(key, 1000), cost+int(c))
        assert min(new.values()) == C[j]
        assert C[j] == max(j, (3*j-3)//2+int(j % 4 == 2))
        state = new


def oler():
    assert 3*577351**2 > 10**12 and 2*707107**2 > 10**12
    for i in range(8, len(R)):
        z = Fraction(R[i], 1000)
        assert 577351*z*z+1707107*z < i*10**6


def depths(m):
    s = B//(1000*m)
    assert s*1000*m == B
    a = [s*v for v in R for _ in range(4)]
    for k in range(1, 22):
        h = B//2 - (500*s)*k
        assert s*R[-1] <= h <= B//2
        a.extend([h]*(2*(C[k]-C[k-1])))
    assert len(a) == 120
    return a


def orbit(x):
    for u, v in product((x, B-x), (0, B)):
        yield u, v
        yield v, u


def check_potential():
    # Measure supported on the orbits of the 120 depths at t=1/29.
    w = Counter(q for v in depths(29) for q in orbit(v))
    assert sum(w.values()) == 960
    scale = 8*B*Q

    def low(x, y=0):
        return sum(a*isqrt(Q*Q*((x-i)**2+(y-j)**2))
                   for (i, j), a in w.items())

    def high(x, y=0):
        return low(x, y)+960

    h0 = R[-1]*(B//40000)
    u0 = high(h0)
    step = B//D
    gap = min(low(i+step)+low(j+step)-high(i, j)-u0
              for i in range(0, B//2, step)
              for j in range(0, i+1, step))
    print("scale", scale, "mixed potential margin", gap)
    assert gap > 0

    lower_energy_twice = sum(low(v) for v in depths(29))
    for m in (40, 29):
        num = 2*sum(high(v) for v in depths(m))-lower_energy_twice
        print("endpoint", m, "upper", num, "over", 2*scale)
        assert num < 5506 * 2*scale


if __name__ == "__main__":
    strips()
    oler()
    check_potential()
    assert trial(29000) > 5508
    print("strict separation through 1/29")
