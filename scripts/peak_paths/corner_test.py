"""Exact tests for CornerExclusions. All comparisons are in Q[sqrt(3)]."""
from math import gcd
from frontier import sign

assert __debug__


def mul(a, b):
    x, y = a
    u, v = b
    return (x*u+3*y*v, x*v+y*u)


def cmp(a, j, b, k):
    return sign(j*a[0]-k*b[0], j*a[1]-k*b[1])


def side(num, den):
    assert sign(*num) > 0 and sign(*den) > 0
    if cmp(num, 100, den, 264) < 0:
        return "low"
    assert cmp(num, 10000, den, 29282) > 0
    return "high"


def ordinary():
    low = []
    totals = [0]*3
    for H in range(1, 100):
        for B in range(H+1, 2*H+1):
            if sign(-B-3, H+1) <= 0 or sign(-B-6, H+2) >= 0:
                continue
            b = 2 if gcd(B, H) % 2 == 0 else H % 2
            totals[b] += 1
            if not b:
                continue
            verdict = side(mul((2*B, 2*H), (-B-3, H+1)),
                           mul((2*b, b), (-B, H)))
            F = 3*(H+1)**2-(B+3)**2
            assert (verdict == "low") == (F in (2, 3) or H in (5, 6, 8))
            if verdict == "low":
                low.append((H, B, F))
    assert low == [(5, 7, 8), (6, 8, 26), (8, 12, 18), (10, 16, 2),
                   (25, 42, 3), (40, 68, 2)]
    # Lower bound for H>=100, minimum at H=100.
    for b, F in [(1, 8), (2, 18)]:
        H = 100
        num = mul((2*F, 0), (-6, 2*H+2))
        den = mul((2*b, b), (F-6*(H+1), 6*(H+1)))
        assert cmp(num, 1, den, 3) > 0
    print("Ordinary, by number of fixed sites", totals, "low cases", low)


def exceptional():
    # CycleCounts (2), AllLevels Theorem 2. List only b>0.
    extra = {(1, 11, -5): [1], (1, 23, -16): [1, 3], (1, 23, -7): [3],
             (1, 26, -9): [3], (2, 3, 0): [1], (2, 11, -6): [2],
             (3, 2, 1): [1], (3, 3, 0): [1], (4, 2, 1): [1],
             (5, 2, 1): [1], (5, 3, 0): [1]}
    for (g, d, a), orders in extra.items():
        for h in orders:
            if (g, d, h) == (4, 2, 1):
                # u=(s-1)/4. Check the decreasing root is in (.33,.34).
                # 4s*u * [theta*v(1-v)R^2 - R - (theta*(1-u)-1)/u].
                # v(1-v) = 2s/16. Multiply the whole test by 8.
                for t, expected in [(33, 1), (34, -1)]:
                    num = mul((-1, 1), (0, 2))
                    assert sign(num[0]*t*t-24*t*100-80*10000,
                                num[1]*t*t+8*t*100+48*10000) == expected
                continue
            b = 2 if g % 2 == 0 else 1
            if (g, d, h) == (2, 3, 1):
                # 2 - 1/(theta*(1-z/2)).
                W = (g*(2*d+a), -g)
                assert side((2*W[0], 2*W[1]-8), W) == "low"
                continue
            p = (h-h*a)//d
            while sign(-p*d-a*h, h) < 0:
                p -= 1
            while sign(-(p+1)*d-a*h, h) > 0:
                p += 1
            q = (-pow(p, -1, h)) % h if h > 1 else 1
            c = (1+p*q)//h
            assert h*c-p*q == 1
            # L=(dc+qa-qs)/d, W=4s*theta*L.
            W = (g*(d*c+q*a), -g*q)
            J = ((c-p)*d+(q-h)*a, h-q)
            num = (2*g*d*W[0], g*d*(2*W[1]-4))
            den = mul((b*J[0], b*J[1]), W)
            assert (side(num, den) == "low") == (g != 5)
    print("Exceptional comparisons and first even steps verified.")


ordinary()
exceptional()
