"""Arithmetic and order regression for MovingPairs (synthetic input tests)."""
from itertools import islice
from math import isqrt
from random import Random

from packet_comparison import center
from packet_cuts import grid
from pell_comparison import seeds

assert __debug__


def check_chart(b, h, exponent, rng):
    M, k, N, _, _, T, _ = grid(b, h, exponent)
    D = 3*h*h-b*b
    a = (b-D*(-pow(b-h, -1, h) % h))//h
    W = isqrt(k//k.bit_length())

    def near(s):
        return center(T*s, N)

    def prime(s):
        return (2-a)*s-D*((T*s-near(s))//N)

    def motion(x, p, q):
        return [x, x+near(p)+q, x+near(prime(p))+prime(q)]

    small = broad = checks = walls = ties = 0
    good = [x for x in range(1, W//3) if 100*abs(near(x)) < N]
    assert good
    for d in [2, 16, 512, 2048, 8192, 16384]:
        for j in range(4):
            p, q = rng.choice(good), rng.choice(good)
            x = rng.randrange(-d//2, d//2+1)
            X = rng.randrange(N)
            if j % 2 == 0:
                X -= (X+x+1) % M
            Y = T*(X+x) % N
            # Representative hit time can move across many unit cells.
            if d < W:
                candidates = [z for z in good if z <= d//6]
                s = rng.choice(candidates) if candidates and j else 0
                assert abs(prime(s)) < d or s == 0
                t = rng.choice(good)
                if 8*d*abs(near(t)) >= N:
                    t = 0
                py, qy = q+s+t, p+j
                ip, iq = p, q+s
                small += 1
            else:
                py, qy = rng.choice(good), rng.choice(good)
                ip, iq = p, py
                broad += 1
            assert abs(near(ip))+abs(near(iq)) < N//10
            XX = motion(X, p, q)
            YY = motion(Y, py, qy)
            I = motion(X+x, ip, iq)
            J = motion(Y, iq, ip)
            # Compute the enlarged list independently as constant differences.
            vectors = [(u, near(u)) for u in range(-5*d, 5*d+1)
                       if abs(near(u))*d <= 7*N]
            for w in range(3):
                assert (T*I[w]-J[w]) % N == 0
                assert abs(center(I[w]-XX[w], N)) <= 2*d
                assert abs(center(J[w]-YY[w], N))*d <= 3*N
                hits = set()
                for u in range(-2*d, 2*d+1):
                    c = XX[w]+u
                    if abs(center(T*c-YY[w], N))*d <= 3*N:
                        hits.add((c % N, T*c % N))
                larger = {((I[w]+s) % N, (J[w]+t) % N) for s, t in vectors}
                assert hits <= larger
                checks += len(hits)
                walls += sum((v+1) % M == 0 for v, _ in hits)
                for v, z in hits:
                    assert (v-z) % M == 0 and (T*z-v) % N == 0
                if d < W and j == 0:
                    assert (I[w]-XX[w]-x) % N == 0
                    ties += 1
    return small, broad, checks, walls, ties


def prefixes(points, end, size):
    sums = [0]*size
    yield 0, sums[:]
    by_step = {}
    for n, i, amount in points:
        assert 1 <= n <= end
        by_step.setdefault(n, []).append((i, amount))
    for n in sorted(by_step):
        yield n-1, sums[:]
        for i, amount in by_step[n]:
            sums[i] += amount
        yield n, sums[:]
    yield end, sums[:]


def check_levels(rng):
    # First work toward the right end. Mirror time and slots for the dual test.
    trials = bounds = events = 0
    for _ in range(600):
        size = rng.randrange(1, 9)
        levels = [200*12**j for j in range(rng.randrange(1, 5))]
        ends = [3*levels[-1]+rng.randint(-2, 2) for _ in range(3)]
        weights = [7, 3]   # two positive integer weights summing to 10
        starts, weighted = [], []
        for factor, end in zip(weights, ends):
            old = []
            for L in levels:
                for i in range(size):
                    for _ in range(rng.randrange(4)):
                        step = end+1-rng.randint(L, 2*L)
                        amount = rng.randint(1, 4*L)
                        old.append((step, i, amount))
                        weighted.append((L, i, factor*amount))
            # Smallest starts in successive slots obeying all lower bounds.
            tests = list(prefixes(old, end, size))
            st = []
            for i in range(size):
                a = max(v[i]-n for n, v in tests)
                if i:
                    a = max(a, st[-1]+max(v[i]-v[i-1] for _, v in tests))
                st.append(a)
            starts.append(st)
        end = ends[2]
        top = 1000*end
        original = [sum(w*t for w, t in zip(weights, col))
                    for col in zip(*starts)]
        new = [(end+1-(2*L//3-i*4), i, mass)
               for L, i, mass in weighted]
        events += len(new)
        changes = [sum(m for _, j, m in new if j == i) for i in range(size)]
        for rev in [False, True]:
            actual = new
            st = original
            if rev:
                st = [top-x-10*end+y for x, y in zip(original, changes)][::-1]
                actual = [(end+1-n, size-1-i, m) for n, i, m in new]
            for t, used in prefixes(actual, end, size):
                us = [s+10*t-v for s, v in zip(st, used)]
                assert min(us) >= -40 and max(us) <= top+40
                assert us == sorted(us)
                bounds += size
            trials += 1
    return trials, bounds, events


if __name__ == "__main__":
    rng = Random(108)
    data = [check_chart(b, h, e, rng) for b, h in islice(seeds(), 5)
            for e in [15, 17]]
    print("grids, narrow, broad, actual hits, wall hits, integer ties:",
          len(data), *map(sum, zip(*data)))
    print("transfers, checked values, input amounts:", *check_levels(rng))
