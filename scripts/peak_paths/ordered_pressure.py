"""Integer regression for OrderedPressure. No square-packing assumption.

The period is M units. Independently compare cut costs with a packing
of paths and check the signed value by a feasible dual test table.
"""
from functools import lru_cache
from random import Random

M = 12


def check(S, q, l, J, rows):
    h = len(S)
    a = l - J
    assert 0 < q < h and 0 < a < l

    def site(i):
        return S[i % h] + M * (i // h)

    def p(x):
        # right limit at each integer
        return max(i for i in range(-h, 6*h) if site(i) <= x)

    def copies(i):
        for idx, (slot, t, f) in enumerate(rows):
            if slot == i % h:
                yield idx, t - (i // h)*M, f

    # All optimal paths in (8) can start in the zeroth copy.
    paths = set()

    def extend(i, slot, first, last, mask):
        score = min(J-last, site(slot-q+1)-a) - max(-first, site(i-1))
        if score > 0:
            paths.add((mask, score))
        for num, t, f in copies(slot+1):
            if f > 0 and t >= last:
                assert not (mask & (1 << num))
                extend(i, slot+1, first, t, mask | (1 << num))

    for num, (i, t, f) in enumerate(rows):
        if f > 0:
            extend(i, i, t, t, 1 << num)

    @lru_cache(None)
    def reward(mask):
        return max([0] + [r + reward(mask ^ u) for u, r in paths if u & mask == u])

    # Positive weights are all one, negatives are arbitrary.
    value = reward(sum(1 << i for i, (_, _, f) in enumerate(rows) if f > 0))

    # On each unit x-cell choose cuts by dynamic programming. A cut
    # rank t means that all integer times strictly below t are before it.
    def integral(positive):
        opt, cuts, naive = 0, {}, 0
        for x in range(M):
            i0, i1 = p(x)+1, p(x+a)+q
            left, right = -x, J-x
            state = {left: (0, ())}
            weights = []
            for i in range(i0, i1+1):
                w = [0]*J
                for _, t, f in copies(i):
                    if left <= t < right:
                        w[t-left] += max(f, 0) if positive else f
                weights.append(sum(w))
                nxt = {}
                best, partial = None, 0
                for t in range(left, right+1):
                    if t in state:
                        cand = (state[t][0]-partial, state[t][1])
                        if best is None or cand < best:
                            best = cand
                    if best is not None:
                        nxt[t] = best[0] + partial, best[1] + (t,)
                    if t < right:
                        partial += w[t-left]
                state = nxt
            score, ts = state[right]
            opt += score
            naive += min(weights)
            cuts[x] = (i0, i1, ts)
        assert opt <= naive

        # Values of U at integer nodes from the selected cuts.
        @lru_cache(None)
        def U(i, t):
            v = 0
            for x in range(-t, J-t):
                i0, i1, ts = cuts[x % M]
                slot, time = i - h*(x//M), t + M*(x//M)
                v += slot >= i1 or (slot >= i0 and time < ts[slot-i0])
            return v

        for i in range(h):
            for t in range(-2*M, l+2*M):
                u = U(i, t)
                assert U(i-1, t) <= u <= J and u >= 0
                assert U(i+h, t- M) == u and U(i, t+1) <= u+1
                if t <= -site(i):
                    assert u == 0
                if t >= l-site(i-q+1):
                    assert u == J
                # Dual coefficients computed from the two adjacent
                # nonnegative slack measures in Proposition 2.
                if -site(i) < t < l-site(i-q):
                    b = l-site(i-q)
                    r = b-max(-site(i-1), t)-max(0, l-site(i-q+1)-t)

                    def tail(j):
                        lo = max(t, -site(j))
                        hi = l-site(j-q+1)
                        return sum(1-U(j, k+1)+U(j, k) for k in range(lo, hi))
                    assert u-U(i-1, t) == r+tail(i)-tail(i-1)
        assert opt == sum((U(i, t)-U(i-1, t))*(max(0, f) if positive else f)
                          for i, t, f in rows)
        return opt, naive

    pos, naive = integral(True)
    signed = integral(False)[0]
    assert signed <= pos and pos == value
    return signed, pos, naive


def main():
    rng = Random(231247)
    active = ordered = signed = 0
    for n in range(1200):
        h = rng.randint(3, 7)
        q = rng.randrange(1, h)
        S = sorted([0] + [rng.randrange(M+1) for _ in range(h-1)])
        l = rng.randint(24, 36)
        J = l - rng.randint(1, 14)

        def site(i):
            return S[i % h] + M * (i // h)

        rows = []
        u = rng.randrange(15)
        for j in range(12):
            i = (n+j) % h
            lo, hi = -site(i)+1, l-site(i-q)
            t = u if j < 4 and lo <= u < hi and n % 3 == 0 else rng.randrange(lo, hi)
            f = 1 if rng.randrange(6) else -rng.randint(1, 3)
            rows.append((i, t, f))
        c, flow, simple = check(S, q, l, J, rows)
        active += flow > 0
        ordered += flow < simple
        signed += c < flow
    assert min(active, ordered, signed) > 100
    print(f"1200 tables, {active} positive flows, {ordered} strict order bounds, "
          f"{signed} strict signed bounds")


if __name__ == "__main__":
    main()
