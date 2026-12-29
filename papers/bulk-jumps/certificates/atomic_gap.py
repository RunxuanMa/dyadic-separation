"""Integer checks for the slant swaps and horizontal test in AtomicGap."""
from itertools import product
from fractions import Fraction as Q


def slant_tests(steps=6):
    count = [0, 0, 0, 0]
    for interior in product((-1, 1), repeat=steps):
        for tails in product((-1, 1), repeat=2):
            signs = (tails[0], *interior, tails[1])
            for inc in product((-1, 0, 1), repeat=steps):
                d = (0, *inc, 0)
                u = [0]
                for z in inc:
                    u.append(u[-1] + z)
                c = max(u[0], u[-1])
                # Four times F, kappa=1/4.
                f = [4*(c-p) + max(c-p, 0)**2 for p in u]
                val = sum((a-b)*t for a,b,t in zip(signs, signs[1:], f))
                # A full-plane word can be optimized for a fixed number of
                # positive steps by sorting the increments from smallest up.
                cost = sum(a*b for a,b in zip(signs, d))
                if cost == 2*sum(sorted(d)[:signs.count(1)]) - sum(d):
                    assert val >= 0
                    count[0] += 1
                    count[1] += val > 0
                # Half-plane: incoming -, outgoing +. Only swaps to the
                # right are used. Include both additional tail steps.
                if tails == (-1, 1):
                    least = 2
                    for sign, z in zip(signs, d):
                        if sign == -1:
                            least = min(least, z)
                        elif z > least:
                            break
                    else:
                        assert val >= 0
                        count[2] += 1
                        count[3] += val > 0
    print("full (total, strict), half (total, strict)", count)
    assert all(count)


def horizontal():
    checks = 0
    for p, lam, gap, k in product(range(1, 19), range(1, 6), range(-9, 10), range(5)):
        t = Q(p, 25)
        a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        # Let g=1/lam and s=2. Only algebra with g/s is used in (4).
        g = Q(1, lam)
        h = b/g
        k0 = Q(k, 20)
        k1 = (1+k0)*(1+g/2)-1
        z0 = Q(gap, 5)
        z1 = z0 + (1-a)/(2*g)
        r = max(z0, 0)
        actual = 2*a*(z1 + k1*max(z1, 0)**2 - z0 - k0*r*r)
        lower = g*h*(a/(1+a)*(1+2*k0*r)*h + a*(1+k0)*r*r/h)
        assert actual >= lower
        checks += 1
    print("horizontal contacts", checks)


if __name__ == "__main__":
    slant_tests()
    horizontal()
