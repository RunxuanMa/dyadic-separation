"""Integer and rational regressions for StepRecovery.md, no LP solver needed.

The reflected arrays contain synthetic tails on the actual two orders.
They are not asserted to be optimal configurations.
"""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from random import Random

assert __debug__


def clip(x, k):
    return max(-k, min(x, k))


def var(a):
    return sum(abs(x-a[i-1]) for i, x in enumerate(a))


def trial(b, h, exponent, rng):
    M, k = b, h
    for _ in range(exponent):
        M, k = 2*M+3*k, M+2*k
    N = 2*M*k
    Z = 2*k*pow(k, -1, M)
    T = Z-1
    p = -pow(b-h, -1, h) % h
    E = h*Z-p*N
    assert E > 6*h and T*T % N == 1
    origin = Z//2-E//5
    centers = sorted({I for j in range(h//2)
                      for I in ((origin+j*T) % N, (-1-origin-j*T) % N)})
    assert len(centers) == h

    def mass(I):
        a, j = divmod(I, N)
        return a*h+bisect_left(centers, j)

    def high(I, step):
        return mass(I+step)-mass(I)-p

    long = [high(I, Z) for I in range(N)]
    short = [high(I, T) for I in range(N)]
    assert set(long) == set(short) == {0, 1}
    a = [long[I]-long[I-Z] for I in range(N)]
    assert all(a[-I] == -a[I] for I in range(N))
    assert all(long[c] for c in centers)
    ends = sorted(centers)
    # Each gap has its own negative left tail and positive right tail.
    # Add reflected downward notches near some right ends.
    raw = [0]*N
    radius = 23
    amplitude = 200000
    assert min((ends[j]-ends[j-1]) % N for j in range(h)) > 4*radius
    for j, c in enumerate(ends):
        for t in range(radius):
            i = (c-t) % N
            value = amplitude//(1+t)
            if t == 7 and j % 3:
                value -= 300
            raw[i], raw[-i] = value, -value
    assert all(raw[-i] == -w for i, w in enumerate(raw))
    J = 3
    near = [raw[(i+Z) % N]-raw[i] for i in range(N)]
    for i in range(N):
        window = [(i+j) % N for j in range(J+1)]
        if not any(long[m] for m in window):
            assert max(near[m] for m in window) >= 0
    assert min(raw[i+1]-raw[i] for i in range(N-1) if i not in centers) >= 0

    K3, K2 = 3000, 4000
    assert all(not a[i] or a[i]*x >= 0 for i, x in enumerate(raw))
    active = repeat = 0
    for rank in (2*h, 4*h, 8*h, 40*h):
        sigma = sorted(map(abs, raw), reverse=True)[rank]
        tau = max(16*K2, 4*sigma)
        v = [clip(x, tau) for x in raw]
        cost = sum(max(0, abs(x)-K2) for x in v)
        if tau > 16*K2:
            assert 8*cost >= rank*tau
        assert sum(abs(x) > tau//2 for x in raw) <= rank
        hit = Counter()
        paths = h*6
        for i, x in enumerate(v):
            if abs(x) <= K2:
                continue
            dest = i if x > 0 else (-i) % N
            for u in range(paths+1):
                if long[dest]:
                    break
                options = [(dest+j) % N for j in range(J+1)]
                high_starts = [t for t in options if long[t]]
                if high_starts:
                    dest = high_starts[0]
                    break
                dest = (next(t for t in options if near[t] >= 0)+Z) % N
            else:
                raise AssertionError("horizontal depth")
            terminal = dest if x > 0 else (-dest) % N
            assert abs(a[terminal]) == 1
            assert a[terminal]*v[terminal]-K3 >= abs(x)-K2
            hit[terminal] += 1
            active += 1
            repeat += terminal != i
        m = max(hit.values())
        assert m <= (paths+1)*(J*(paths+1)+1)
        assert cost <= m*sum(abs(y)*max(abs(x)-K3, 0) for x, y in zip(v, a))
        truncated = [clip(x, K3) for x in raw]
        assert sum(z*(x-y) for z, x, y in zip(a, v, truncated)) == sum(
            abs(z)*max(0, abs(x)-K3) for z, x in zip(a, v))
    # Subtract the mean exactly, by multiplying the primitive by N.
    t = [clip(x, K2) for x in raw]
    for _ in range(3*h):
        t[rng.randrange(N)] += rng.randrange(-4, 5)
    B = [(1-2*short[i])*(t[(i+T) % N]-t[i]) for i in range(N)]
    total = sum(B)
    steps = [N*B[i*T % N]-total for i in range(N)]
    integral = [0]
    for step in steps:
        integral.append(integral[-1]+step)
    assert integral.pop() == 0
    DT = [integral[(i+T) % N]-integral[i] for i in range(N)]
    DZ = [integral[(i+Z) % N]-integral[i] for i in range(N)]
    assert not sum(DT) and var(DT) == N*var(B)
    assert max(map(abs, DT)) <= var(DT)
    assert max(map(abs, DZ)) <= var(DT)+max(map(abs, steps))
    return N, active, repeat


def trim():
    cases = 0
    for n in range(17, 50):
        for threshold in range(1, n//4):
            tau = F(threshold, n)
            for j in range(n+1):
                u = F(j, n)
                c = min(1, max(0, (u-tau)/(1-2*tau)))
                assert abs(u-c-clip(u, tau)) <= 4*tau*u
                assert abs(u-c) <= tau
                cases += 1
    return cases


if __name__ == "__main__":
    random = Random(1307)
    specs = [(5, 4, 2), (5, 4, 3), (19, 12, 1), (19, 12, 2),
             (47, 28, 1), (61, 36, 1)]
    tests = [trial(b, h, j, random) for b, h, j in specs]
    print("grids, steps, excesses, moved, trimming checks:",
          len(tests), *map(sum, zip(*tests)), trim())
