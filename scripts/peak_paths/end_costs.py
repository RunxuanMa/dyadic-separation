"""Signed integer checks for EndCosts.md. The overlap is a prefix at x
and a suffix at y. The weight array and both end slot changes are free.
"""
from itertools import combinations_with_replacement, product
from random import Random

assert __debug__


def test(fees, new, common, old, p, q, r):
    # Slot ranges at x,y are [0,q] and [p,r]. Distinct times at y only,
    # both, and x only occur in that order. Zero lengths are allowed.
    assert 0 <= p <= q < r + 1 and 1 <= q and p < r
    assert len(fees) == new + common + old

    def costs(first, last, start, count):
        return [(sum(fees[t + start][i] for t, i in enumerate(A)), A)
                for A in combinations_with_replacement(range(first, last + 1), count)]

    x = costs(0, q, new, common + old)
    y = costs(p, r, 0, new + common)
    gx, gy = min(x)[0], min(y)[0]
    mx = [A for a, A in x if a == gx]
    my = [B for b, B in y if b == gy]

    def skip(vals, i, minimum):
        return min(z for z, A in vals if i not in A) - minimum

    exact = strict = 0
    if p == 0:
        delta = skip(y, 0, gy) - skip(x, 0, gx)
        bound = sum(max(0, f[1] - f[0]) for f in fees[:new])
        assert delta <= bound
        exact += (0 < delta == bound)
        strict += (delta < bound)
    if q == r:
        delta = skip(x, r, gx) - skip(y, r, gy)
        bound = sum(max(0, f[r-1] - f[r]) for f in fees[new+common:])
        assert delta <= bound
        exact += (0 < delta == bound)
        strict += (delta < bound)
    # Directly enumerate the best continuation with the comparison
    # constraint, without using the proposed min/max construction.
    for a, A in x:
        extension = min(b for b, B in y
                        if all(i <= j for i, j in zip(A, B[new:])))
        assert extension - gy <= a - gx
    for b, B in y:
        extension = min(a for a, A in x
                        if all(i <= j for i, j in zip(A, B[new:])))
        assert extension - gx <= b - gy
    return (1, len(x)+len(y), int(len(mx) > 1 or len(my) > 1), exact, strict)


def cases():
    # Exhaust all signed ternary tables on two slots and up to four times.
    row = tuple(product((-1, 0, 1), repeat=2))
    for n in range(5):
        for fees in product(row, repeat=n):
            for i in range(n+1):
                for j in range(i, n+1):
                    yield test(fees, i, j-i, n-j, 0, 1, 1)
    # Several slots with possible changes at both ends.
    rng = Random(9601)
    for _ in range(2500):
        r = rng.randrange(2, 5)
        q = rng.randrange(1, r + 1)
        p = rng.randrange(min(q, r-1)+1)
        a, b, c = (rng.randrange(3) for _ in range(3))
        fees = [[rng.choice((-3, -2, -1, 0, 0, 0, 1, 2, 3))
                 for _ in range(r+1)] for _ in range(a+b+c)]
        yield test(fees, a, b, c, p, q, r)


if __name__ == "__main__":
    print("table pairs, transports, ties, sharp positive, strict bounds")
    print(*map(sum, zip(*cases())))
