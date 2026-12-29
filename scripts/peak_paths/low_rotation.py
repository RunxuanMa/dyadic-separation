"""Exact finite regression for LowRotation. Standard library only."""
from itertools import product
from math import gcd
from random import Random

from two_limits import Q, R, d, s

assert __debug__
l = 1+s


def mod(x):
    return x-x.floor()


def in_ring(x):
    return x.a.denominator == x.b.denominator == 1


def code(j):
    return mod(R+j*d)


def signs(j):
    u = code(j)-R
    return (-1 if j % 2 else 1), int(u.a+u.b) % 2


def digits(x):
    result = []
    while x != R:
        t = (2+s)*x
        result.append(t.floor()-1)
        x = mod(t)
        assert len(result) < 40
    return result


def check_codes():
    codes = range(-60, 61)
    pairs = related = 0
    for j in codes:
        x = code(j)
        assert not in_ring(x)
        before = digits(x)
        m = len(before)+4
        delta = Q(1)
        for _ in range(m):
            delta *= d
        for eps in (-1, 1):
            assert digits(x+eps*delta) == before+[0]*3+[eps]
        for k, eps in product(codes, (-1, 1)):
            y = code(k)
            a, u = signs(j)
            b, v = signs(k)
            assert in_ring((x-eps*y)/2) == (u == v and a == eps*b)
            pairs += 1
            related += int(in_ring((x-eps*y)/2))
    return len(codes), pairs, related


def check_seed(h, b, half, seed):
    rng = Random(seed)
    q = b-h
    g = q-1
    e = Q(1)/(b+s*h)
    p0 = (-pow(q, -1, h)) % h
    z = (p0+e)/h
    J = 2*s/(s*h-b)
    a = l-J
    assert in_ring(Q(h)*z-e) and mod(q*z+e*l) == 0
    S = [x/2 for x in half]+[1-x/2 for x in half[::-1]]

    def site(i):
        n, j = divmod(i, h)
        return n+S[j]

    def last(x):
        n = x.floor()
        return h*n+sum(t <= x-n for t in S)-1

    def phase(i, t):
        return mod((Q(i)+Q(1)/2)*z+e*t)

    def gap(i, t):
        return -site(i) < t < l-site(i-q)

    def low(i, t):
        return -site(i) < t < l-site(i-g)

    def locate(y):
        # Physical phase lookup, using ordinary lifts alone.
        found = []
        for v in range(h):
            t = mod(y-(Q(v)+Q(1)/2)*z)/e
            if t > l+1:
                t -= Q(1)/e
            if gap(v, t):
                found.append((v, t))
        assert len(found) == 1
        return found[0]

    def to_low(i, t):
        while t < -site(i):
            i, t = i+g, t+l
        while t > l-site(i-g):
            i, t = i-g, t-l
        assert low(i, t)
        return i, t

    def physical_block(y):
        i, t = locate(y)
        assert low(i, t)
        j, u = locate(mod(y-z))
        return [(i, t)]+([] if low(j, u) else [(j, u)])

    y = Q(17)/101
    for _ in range(2):
        i, t = locate(y)
        if low(i, t):
            break
        y = mod(y+z)
    assert low(i, t)
    blocks = doubles = hits = 0
    for step in range(28):
        v, tau = to_low(i+step, t)
        assert phase(v, tau) == y
        block = physical_block(y)
        j, u = to_low(-v, -tau)
        reflected = physical_block(phase(j, u))
        assert len(block) == len(reflected)
        for (w, x), (r, f) in zip(block, reversed(reflected)):
            assert mod(phase(w, x)+phase(r, f)) == 0
        blocks += 1
        doubles += len(block)-1
        for _ in range(4):
            x = Q(rng.randrange(1, 139))/139
            P, T = last(x)+1, last(x+a)+q
            old, new = [], []
            for j, u in block:
                for n in range(-6, 7):
                    r, f = j+n*h, u-n
                    if P <= r <= T and -x < f < J-x:
                        old.append((r, f))
            # Enumerate all possible lifts in the rectangle using
            # t' + i'/h = tau + v/h + m*(l + g/h).
            lo = ((Q(P-v)/h-x-tau)/(l+Q(g)/h)).floor()
            hi = ((Q(T-v)/h+J-x-tau)/(l+Q(g)/h)).floor()
            for m in range(lo, hi+1):
                for n in range((P-v-m*g)//h, (T-v-m*g)//h+1):
                    r, f = v+n*h+m*g, tau-n+m*l
                    if P <= r <= T and -x < f < J-x:
                        new.append((r, f))
            assert sorted(new) == sorted(old)
            hits += len(old)
        y = mod(y+z)
        if not low(*locate(y)):
            y = mod(y+z)
        assert low(*locate(y))
    return blocks, doubles, hits


def check_cuts():
    rng = Random(17)
    count = 0
    for _ in range(256):
        fees = [[rng.randrange(-6, 7) for _ in range(7)] for _ in range(9)]
        # Exhaust the previous slot in computing the ordered minimum.
        def cost(i, j):
            row = [0]*(j+1-i)
            for f in fees:
                row = [min(row[:r+1])+f[i+r] for r in range(j+1-i)]
            return min(row)

        c = {(i, j): cost(i, j) for i in range(7) for j in range(i, 7)}
        for i, j in c:
            if i < j < 6:
                assert c[i+1, j+1]-c[i, j+1] <= c[i+1, j]-c[i, j]
                count += 1
    return count


if __name__ == "__main__":
    print("codes, signed pairs, relations:", *check_codes())
    print("adjacent submodularity checks:", check_cuts())
    trials = []
    for h in range(6, 26, 2):
        b = (s*h-(3-s)).floor()
        if gcd(h, b) != 1 or not 3-s < s*h-b < 6-2*s:
            continue
        for half in (sorted(code(i*7-17) for i in range(h//2)),
                     [R]*(h//4)+[1-R]*(h//2-h//4)):
            trials.append(check_seed(h, b, half, 89+len(trials)))
    print("tables, blocks, doubles, hits:", len(trials), *map(sum, zip(*trials)))
