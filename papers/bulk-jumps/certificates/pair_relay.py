"""Exact tests for ChainRanges and PairRelay, including zero and short runs."""
from fractions import Fraction as Q
from itertools import combinations, product


def margins():
    eta = Q("0.0012")
    L, c, k, slope = map(Q, ("1.004", ".198", ".518", "1.0287"))
    assert 3*(Q(".575") + Q(".002"))**2 < 1
    numerator = Q(1, 8) * (Q(".7504") - Q(".575") * Q("1.2704"))
    assert 0 < numerator**2 < 3*Q(".0015")**2
    assert 1 + Q(".0015") + 2*eta < L
    assert min(2*k*Q(".2"), 1-k) > c
    assert (1+c/(1-k))**2 < 2
    assert 2*k/L > slope
    for E in (Q("1.29130"), Q("1.29600")):
        assert Q(5, 4)*L**2 < E < Q(3, 2)*L**2
        assert E + c*(Q(3, 2)*L**2-E) > slope*E*L
        assert slope*(1-E/48) > Q("1.0009")
        assert slope*(1-E/12) < 1
    assert 1 + 5*Q("0.0001") == Q("1.0005")
    return slope*(1-Q("1.296")/48)


# Decreasing order, allowing arbitrary number of terms and unused budget.
def partitions(n, upper):
    yield ()
    for i in range(1, min(n, upper)+1):
        for tail in partitions(n-i, i):
            yield (i,)+tail


def run_checks(n):
    # x_i=a_i/n and w_i=b_i/(500*n)
    count = equality = 0
    for a in partitions(n, n):
        if not a:
            continue
        if 5*a[0] < n:
            b = [min(250*n, 2000*i) for i in a]
        else:
            b = [259*i for i in a]
            b[0] = 500*n - (b[1] if len(b)>1 else 0)
        assert all(259*i <= j <= min(500*n, 2500*i)
                   for i, j in zip(a, b))
        assert sum(sorted(b, reverse=True)[:2]) <= 500*n
        s2 = sum(i*i for i in a)
        dist = min(abs(2*s2-m*n*n) for m in range(3))
        gap = 2*(sum(i*j for i, j in zip(a, b))-500*s2)-99*dist
        assert gap >= 0
        count += 1
        equality += gap == 0
    assert equality == 2  # (n,) and (n/2,n/2)
    return count, equality


def chain_checks():
    # Exact half-integer distance inequality with up to four runs.
    n = 8
    values = {sum(i*i for i in a) for a in partitions(n, n)}
    def distance2(x):
        rem = (2*x) % (n*n)
        return min(rem, n*n-rem)
    count = 0
    for a, b in product(values, repeat=2):
        assert distance2(a+b) <= distance2(a)+distance2(b)
        count += 1
    # Equality of old and new penalties is not automatic.
    steps = (Q(".8"), Q(".19"), Q("0.01"))
    assert sum(steps) == 1
    assert sum(steps)-max(steps) > sum(steps)-max(
        i+j for i, j in combinations(steps, 2)) > 0
    return count


if __name__ == "__main__":
    print("forced count", margins())
    print("lists and sharp cases", *run_checks(36))
    print("pairs of square sums", chain_checks())
