"""Integer regression for WallCuts.md on periodic signed data.

One time/height period consists of m units. All heights of interest are
integrated by unit intervals. No floating point arithmetic is used.
"""

from bisect import bisect_right
from itertools import combinations_with_replacement as ordered
from random import Random

assert __debug__


def check(rng):
    m = 15
    h = rng.randrange(4, 7)
    q = rng.randrange(2, min(4, h)+1)
    J = rng.randrange(m+1, m+7)
    a = rng.randrange(1, 5)
    S = sorted(rng.choices(range(m), k=h))

    def site(i):
        return S[i % h]+m*(i//h)

    def p(x):
        return h*(x//m)+bisect_right(S, x % m)-1

    # Include repeated sites, skipped walls, simultaneous slot marks and
    # marks whose entire weight vector vanishes.
    walls = [i for i in range(0, m, 3) if rng.randrange(4)]
    if len(walls) < 3:
        walls = [0, 6, 12]
    bins = list(zip(walls, walls[1:]+[walls[0]+m]))
    w0 = max(v-u for u, v in bins)
    times = sorted(rng.randrange(u+1, v) % m for u, v in bins if rng.randrange(6))
    marks = sorted(t+n*m for n in range(-3, 5) for t in times)
    grid = sorted(t+n*m for n in range(-3, 5) for t in walls)
    weights = {}
    zero = set(rng.sample(times, rng.randrange(len(times)+1)))
    pos = neg = 0
    for i in range(h):
        A, B = -site(i), J+a-site(i-q)
        for t in marks:
            if not A < t < B or t % m in zero:
                continue
            f = rng.choice((-3, -1, 0, 0, 0, 1, 2, 5))
            weights[i, t] = f
            pos += max(f, 0)*((t < -site(i-1)+w0)+(t > J+a-site(i+1-q)-w0))
            neg += max(-f, 0)

    def row(i, t):
        return weights.get((i % h, t+(i//h)*m), 0)

    choices = []
    direct = minimizers = strict = difference = total = 0
    for x in range(m):  # height x+1/2
        P, R = p(x)+1, p(x+a)+q
        T = [t for t in marks if -x <= t < J-x]
        W = [w for w in grid if -x <= w < J-x]
        assert P <= R and W
        # Direct optimization over the cuts.
        def value(cuts):
            return sum(row(P+bisect_right(cuts, t), t) for t in T)

        best = min((value(cuts), cuts) for cuts in ordered(W, R-P))
        choices.append((P, R, best[1]))
        g_wall = best[0]
        total += g_wall
        left = bool(T) and T[0] < W[0]
        right = bool(T) and T[-1] > W[-1]
        vals = []
        for slots in ordered(range(P, R+1), len(T)):
            price = sum(row(i, t) for i, t in zip(slots, T))
            allowed = (not left or slots[0] == P) and (not right or slots[-1] == R)
            vals.append((price, allowed, slots))
        assert g_wall == min(price for price, ok, _ in vals if ok)
        g = min(price for price, _, _ in vals)
        difference += g_wall-g
        strict += g_wall > g
        for price, _, slots in vals:
            if price != g:
                continue
            minimizers += 1
            end = row(P, T[0])-row(slots[0], T[0]) if left else 0
            if right:
                end += row(R, T[-1])-row(slots[-1], T[-1])
            assert 0 <= g_wall-g <= end
        direct += len(vals)
    assert difference <= w0*(pos+2*neg)

    # Twice the lifted cut value on the height interval (x,x+1).
    def cut(i, x):
        n, v = divmod(x, m)
        i -= h*n
        P, R, internal = choices[v]
        if i < P:
            return -2*x-1
        if i >= R:
            return 2*(J-x)-1
        return 2*(internal[i-P]-n*m)

    def U(i, t):
        return sum(2*t < cut(i, x) for x in range(-t, J-t))

    samples = jumps = 0
    for i in range(h):
        b = site(i-q+1)-a
        for t in range(-site(i), J-b+1):
            u = U(i, t)
            assert u-t == b+sum(2*t < cut(i, x) for x in range(b, site(i)))
            assert U(i-1, t) <= u == U(i+h, t-m)
            if t > -site(i):
                jump = 1+U(i, t-1)-u
                assert jump >= 0 and (jump == 0 or t in grid)
                jumps += jump > 0
            samples += 1
    assert total == sum(f*(U(i, t)-U(i-1, t)) for (i, t), f in weights.items())
    return direct, minimizers, strict, samples, jumps


if __name__ == "__main__":
    rng = Random(850576)
    runs = [check(rng) for _ in range(180)]
    print("tables, assignments, minimizers, strict heights, samples, jumps:",
          len(runs), *map(sum, zip(*runs)))
