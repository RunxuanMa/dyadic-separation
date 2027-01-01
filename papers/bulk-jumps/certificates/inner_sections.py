"""Finite regression checks for InnerSections. No optimum is computed."""
from fractions import Fraction as F
from itertools import product
from random import Random


def exponents():
    # All monomial exponents are affine in eps and the running scale exponent.
    # Test the endpoints of each affine range. Only factors with strict power
    # saving for eps>0 may multiply logarithms.
    count = 0
    for ep in [F(0), F(1, 1000)]:
        u, nu, zeta = F(1, 5)-ep, F(3, 5)+10*ep, ep/100
        w = 1-2*u
        for small, v in ((True, u), (True, zeta), (False, zeta), (False, F(0))):
            # a' = m**(-v). Each list retains separate monomials.
            b, a, q = zeta+2*v, -1+4*v, -1+6*v
            z = [-nu-3*v, -2+4*v, -4] if small else [-nu, -2]
            terms = [b-1+2*v, a, F(-9, 10)+4*v, 5*v-1]
            for j in z:
                terms += [b+j, 6*v+j, 1-2*v+a+j]
                terms += [1+b+a+j, 1+q+j, 2*a+v]
                terms += [F(1, 2)+F(3, 2)*b+j]
            if v == u and small:
                terms += [w-nu, 1-nu-3*u, F(1, 2)-w]
                for j in z:
                    terms += [1+j, F(1, 2)+j+w, 1+j+w/3]
                    assert j <= -F(6, 5)-4*ep
            for p in terms:
                assert p <= -ep, (ep, v, small, p)
                count += 1
    return count


def ceiling_cube(x):
    k = 1
    while k**3 < x:
        k *= 2
    a = k//2
    while k > a+1:
        c = (k+a)//2
        if c**3 < x:
            a = c
        else:
            k = c
    return k


def record_rounding():
    count = 0
    for m, h, n in product([2**j+1 for j in range(1, 71, 3)],
                           [1, 2, 3, 13, 37, 201],
                           [F(0)]+[F(2)**j for j in range(-25, 26, 2)]):
        g = F(7, m)
        target = n**2/(g*h**4)
        k = ceiling_cube(target)
        assert (k-1)**3 <= target <= k**3
        # h*sqrt(g*k) <= h*sqrt(g)+(g*h*n)^(1/3).
        assert (h*h*g*(k-1))**3 <= (g*h*n)**2
        assert (n/(k*h))**3 <= g*h*n
        count += 1
    return count


def clips():
    rng = Random(2276)
    count = 0
    # Paths increase in normal coordinate; columns may go either way.
    # Boundary chain labels are bottom and top, the side planes cut
    # out the open strip 0 < x < 6. The original ports have both ends
    # inside. A clipped segment may need one missing terminal.
    for width in range(1, 8):
        for trial in range(500):
            charge = {x: 0 for x in range(7)}
            direct, augmented, allowance = 0, 0, 0
            bot = [rng.randrange(-55, 56) for _ in range(7)]
            top = [rng.randrange(-55, 56) for _ in range(7)]
            for i in (1, 5):
                bot[i], top[i] = rng.randrange(-4, 5), rng.randrange(-4, 5)
            for _ in range(width):
                x = [rng.randrange(7)]
                for _ in range(3+trial % 13):
                    x.append(min(6, max(0, x[-1]+rng.randrange(-1, 2))))
                mass = rng.randrange(1, 8)
                inside = [0 < i < 6 for i in x]
                if all(inside[:2]):
                    direct += mass*bot[x[0]]
                if all(inside[-2:]):
                    direct -= mass*top[x[-1]]
                for i in range(1, len(x)):
                    if inside[i] != inside[i-1]:
                        charge[x[i] if inside[i] else x[i-1]] += mass
                runs = []
                for i, ok in enumerate(inside):
                    if ok and (not i or not inside[i-1]):
                        runs.append([i])
                    if ok and (i == len(x)-1 or not inside[i+1]):
                        runs[-1].append(i)
                for s, t in runs:
                    if s == t or (s and t < len(x)-1):
                        continue
                    augmented += mass*(bot[x[s]]-top[x[t]])
                    if s or t < len(x)-1:
                        allowance += 4*mass
            assert abs(direct-augmented) <= allowance <= 4*sum(charge.values())
            assert all(not charge[j] for j in (0, 2, 3, 4, 6))
            count += 1
    return count


if __name__ == "__main__":
    print("affine exponents", exponents())
    print("rounded record lengths", record_rounding())
    print("clipped flow families", clips())
