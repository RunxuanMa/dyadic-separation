"""Checks for RayWings, RecordRows, SlantRecords.

Exact exponent checks and an exhaustive finite test of recording order.
The geometric and equilibrium lemmas are proved separately in the text.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re


def wings(nu, eps):
    # All products are tested after division by g ~ m^(-1).
    for z, small in [(Q(1, 6), True), (eps, True), (eps, False), (Q(0), False)]:
        # a=m^(-z); all m-exponents interpolate affinely.
        B, A, U, square = eps+2*z, -1+4*z, 1-z, -1+6*z
        Z = [-nu-3*z, -2+4*z, -4] if small else [-nu, -2]
        assert B < 1-2*z and B < U and A < 0
        assert 1 + A*2 - U < 0
        for cap in Z:
            assert 1+max(B+A, square, B+(B-1)/2)+cap < 0
    assert Q(1, 3)+eps < nu


def endpoint():
    n, g, m = Q(2, 3), Q(-1), Q(1)
    W = Q(2, 3)
    assert W-n == 0  # o, by the hypothesis on M
    assert W+g-n == g
    Z0 = max(-n-Q(1, 2), -Q(4, 3))
    assert Z0 == -Q(7, 6) and Z0 > -Q(4, 3)
    assert Z0+max(W+g/2, Q(1, 6)) == g
    eps = Q(1, 200)
    for z in (Q(1, 6), eps, Q(0)):
        A, B = g+4*z, eps+2*z
        Z = [-n-3*z, -2+4*z, -4] if z != eps else [-n, -2]
        for i, cap in enumerate(Z):
            for j, cost in enumerate([A+m/2, B+(B+g)/2]):
                if cap+cost == g:
                    assert i == j == 0 and z == Q(1, 6)
                    assert -n-Q(1, 2)+z == g  # slope +1, geometric sum
                else:
                    assert cap+cost < g


def dyadic():
    # For given H, peak over R is m^((1-H)/2) in log_m coordinates.
    for i in range(61):
        H = Q(i, 60)
        for j in range(i, 61):
            R = Q(j, 60)
            count = min(R-H, 1-R)
            assert count == (1-H)/2-abs(R-(1+H)/2)
            assert (count-1+R+(1-R))/3 <= (1-H)/6
    for i, j in product(range(61), repeat=2):
        h, N = Q(i, 60), Q(j, 60)
        k = max(Q(0), (2*N+1-4*h)/3)
        loss = max(h+(k-1)/2, N-k-h)
        assert loss == max(h-Q(1, 2), (-1+h+N)/3)


def records():
    count = 0
    # Arbitrary backtracking, missing columns, and both longitudinal directions.
    for steps in product([-1, 0, 1], repeat=8):
        xs = [0]
        for v in steps:
            xs.append(xs[-1]+v)
        if abs(xs[-1]) < 3:
            continue
        X = xs if xs[-1] > 0 else [-x for x in xs]
        first = [X.index(v) for v in range(1, X[-1]+1)]
        assert first == sorted(set(first))
        for mask in range(1 << len(first)):
            kept = [i for j, i in enumerate(first) if mask >> j & 1]
            # 100*y within 1 of the chosen discrete levels 86*j.
            ys = [86*(i//3)+(i % 3)-1 for i in kept]
            js = [(y+43)//86 for y in ys]
            assert all(a <= b for a, b in zip(js, js[1:]))
            assert sum(a < b for a, b in zip(js, js[1:])) <= 2
            count += 1
    return count


if __name__ == "__main__":
    for i in range(501, 1001):
        nu = Q(i, 1000)
        for eps in (Q(0), min(Q(1, 200), (nu-Q(1, 2))/10)):
            wings(nu, eps)
    endpoint()
    dyadic()
    for name in ["RayWings", "RecordRows", "SlantRecords"]:
        file = Path(__file__).resolve().parents[1]/"proofs"/(name+".md")
        source = file.read_text()
        assert source.count("$$") % 2 == 0
        for link in re.findall(r"\]\(([^)]+\.md)\)", source):
            assert (file.parent / link).is_file(), link
    print("Wings, critical exponents and dyadic sums OK.")
    print("Recording checks with deletions and reversals:", records())
