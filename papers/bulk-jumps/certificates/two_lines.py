"""Exact ring enumeration for the oblique two-bond theorem.

Capped uses binary weights. The mixed case uses the smaller-area
estimate with general weights. No libraries outside the standard
library and the two accompanying ring certificates are needed.
"""
from itertools import product, combinations
from patches import xy, openings, fans, remaining

assert __debug__


def evaluate(f):
    return lambda p: f(*xy(p))


def radial(b):
    return [
        evaluate(lambda x, y: max(0, y - b) + max(0, -x)),
        evaluate(lambda x, y: max(0, y - b) + max(0, -x, -y)),
    ]


def equal_rows(m):
    def f(x, y):
        return max(0, x - m, x - y, -y, -x)
    return [evaluate(f), evaluate(lambda x, y: f(y, x))]


def mixed(a, b):
    def m(u, v):
        return evaluate(
            lambda x, y: max(0, x - a) + max(0, -y - u, -x - v + max(0, y - b))
        )
    k = evaluate(lambda x, y: max(0, x - a) + max(0, b - y) + max(0, y - x))
    return [(m(0, 0), 1), (m(1, 0), 1), (m(0, 1), 1), (k, 2)]


def binary(data, f):
    pts, outer, ts, d = data
    v = [f(p) for p in pts]
    assert set(v) == {0, 1}
    q = 2 + sum(x * y for x, y in zip(v, d))
    delta = {}
    for face in ts:
        for i, j in combinations(face, 2):
            if (i, j) not in delta:
                delta[i, j] = -v[i] - v[j]
            delta[i, j] += v[sum(face) - i - j]
    for e, p in outer.items():
        delta[e] += f(p)
        assert delta[e] >= 0
    inner = {k: z for k, z in delta.items() if k not in outer}
    assert len(inner) == 3
    r = sum(max(0, -z) for z in inner.values())
    if q >= 2 and q >= 1 + r and (not r or -1 in inner.values()):
        return None
    if q == 1 and r == 0:
        return {k for k, z in inner.items() if z <= 0}
    return set(inner)


def check_binary(functions, pivot):
    kept = []
    for data in openings():
        tests = [binary(data, f) for f in functions]
        if None in tests:
            continue
        assert not set.intersection(*tests)
        kept.append(fans(data[2]))
    assert kept == [frozenset([pivot])]


def run():
    for k in (1, 2):
        check_binary(radial(k), 0)
        check_binary(equal_rows(k), 1)
    for a, b in product((1, 2), repeat=2):
        todo = remaining(None, mixed(a, b))
        assert [fans(t) for t in todo] == [frozenset([1])]
    print("verified both binary tests, all fan diagonals, and the mixed case")


if __name__ == "__main__":
    run()
