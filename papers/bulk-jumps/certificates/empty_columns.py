"""Finite and exact sanity checks for EmptyColumns. Run with Python 3."""
from fractions import Fraction as Q
from itertools import product


def check(condition):
    if not condition:
        raise ArithmeticError("empty-column check failed")


def successors(p, q):
    return all(max(p[max(0, j - 1):j + 2]) <= q[j] for j in range(len(p)))


def energy(p):
    return sum((x - y) ** 2 for x, y in zip(p, p[1:]))


def check_rows(n):
    rows = list(product(range(3), repeat=n))
    total = 0
    for p in rows:
        for q in rows:
            if not successors(p, q):
                continue
            # Simultaneously flat pairs can be shortened, even at an end.
            flat = [j for j in range(n - 1) if p[j] == p[j + 1] and q[j] == q[j + 1]]
            for subset in range(1 << len(flat)):
                drop = {j for i, j in enumerate(flat) if subset & (1 << i)}
                pp, qq = [tuple(x for j, x in enumerate(t) if j not in drop)
                          for t in (p, q)]
                check(successors(pp, qq))
                check((energy(pp), energy(qq)) == (energy(p), energy(q)))
                total += 1
    return total


def check_width(period):
    total = 0
    for d in range(1, period // 8):
        for r in range(2 * d + 1, 3 * d + 1):
            a = r - d
            for u in range(period + 1):
                for v in range(u, min(period, u + 2 * d) + 1):
                    lo, hi = max(v - a, 0), min(u + a, period)
                    check(hi - lo >= 2 * (r - 2 * d))
                    check(v - d - (r - 2 * d) == v - a)
                    check(u + d + (r - 2 * d) == u + a)
                    total += 1
    return total


def check_prices():
    h = Q(539724, 10**6)
    r = (1 + h*h) / (1 - h + h*h)
    check(1 + h*h < Q("1.2913021019141568998"))
    check(r*r > 3 * (1-Q(".008043"))**2)
    check(2*r < Q("3.437"))
    check(Q(".008043") + Q("3.437")*Q(".00025") < Q(".009"))


if __name__ == "__main__":
    check_prices()
    print("adjacent rows and seam removals", sum(check_rows(n) for n in range(2, 7)))
    print("clipped overlaps", check_width(160))
