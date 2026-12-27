"""Replay the affine identities and digit costs in DigitPrices, in Q(sqrt(3))."""
from two_limits import Q, F, d, s, R, a0, b0, frac, term
from math import gcd

assert __debug__
lam = 2 + s


def rot(x):
    return frac(x - d)


def price(x):
    y = rot(x)
    return d - 2*x + int(x > d) + (y-x)*(a0*(y+x)+b0)


def affine_checks():
    assert lam*d == 1 and lam*R == R + 1
    assert (a0 + b0)*d == a0 and s*(1-d) == 1+d
    cnt = 0
    for l, r in zip([Q(), d, 2*d], [d, 2*d, Q(1)]):
        for x in ((2*l+r)/3, (l+2*r)/3):
            y = rot(rot(x))
            assert price(x)+price(rot(x)) == term(x)+(y-x)*(a0*(y+x)+b0)
            if x > d:
                assert price(x) == a0*(1-2*(x-R)/d)
            cnt += 1
    for l, r, n in ((Q(), d, 3), (d, Q(1), 4)):
        x = d*(1+l)
        y = d*(1+r)
        acc = [Q(), Q()]
        sample = [(2*x+y)/3, (x+2*y)/3]
        for j in range(n):
            # All tests include endpoint limits. No modular cut in the interior.
            assert y <= d or x >= d
            if j:
                assert y <= d or x >= 2*d
            for i in range(2):
                acc[i] += price(sample[i])
                sample[i] = rot(sample[i])
            jump = int(y <= d)
            x, y = x-d+jump, y-d+jump
        assert d <= x < y <= 2*d
        for i, u in enumerate(((2*l+r)/3, (l+2*r)/3)):
            assert acc[i] == price(u) and sample[i] == d*(1+rot(u))
            cnt += 1
    return cnt


def orbit_checks(radius):
    cost = Q()
    x = R
    for _ in range(radius):
        x = frac(x+d)
        cost -= price(x)
    for step in range(-radius, radius+1):
        assert x == frac(R-step*d)
        y, digits = x, []
        while y != R:
            t = (lam*y).floor()
            y = lam*y-t
            digits.append(t-1)
            assert len(digits) <= 30
        value, linear = Q(), Q()
        for t in reversed(digits):
            value += t*t + 2*t*linear
            linear = d*(linear+t)
        assert cost == a0*value and x == R+linear
        assert value >= s*sum(t*t for t in digits)/3
        if step:
            assert value >= 1
        if step not in [0,-1]:
            assert cost - (a0/d+d*(F(34, 100)-a0))*max(linear,Q()) > F(1,15)
        cost += price(x)
        x = rot(x)


def grid_checks():
    cnt = 0
    for h in range(4,105,2):
        b = (s*h - (3-s)).floor()
        if b <= h or gcd(b,h)!=1 or not 3-s < s*h-b < 6-2*s:
            continue
        q = b-h
        p = (-pow(q,-1,h)) % h
        e = Q(1)/(b+s*h)
        z = (p+e)/h
        for x in (d/3, 2*d/3, (1+2*d)/3, (2+d)/3):
            y = rot(x)
            steps = q + (2 if x<d else 3)*h
            for i in sorted({0, h//4, h//2-1}):
                t = (2*i+1)*z-e*x
                total = Q()
                for j in range(1,steps+1):
                    t1 = t+z
                    assert j == steps or not 0 < frac((2*i+1)*z-t1) < e
                    total += frac(t)+frac(t1)-1
                    t = t1
                assert frac(t) == frac((2*i+1)*z-e*y)
                assert total == price(x)+(y-x)*((h*e-a0)*(x+y)-(2+4*i)*e-b0)
                cnt += 1
    return cnt


if __name__ == "__main__":
    print("Affine samples:", affine_checks())
    orbit_checks(1000)
    print("Two-sided orbit checks:", 2001)
    print("Grid-induced sums:", grid_checks())
