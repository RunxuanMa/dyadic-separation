"""Integer checks for TwoMesh. No optimization oracle or floating point."""

from math import isqrt

assert __debug__


def mul(v, w):
    a, b = v
    c, d = w
    return a*c + 3*b*d, a*d + b*c


def norm(v):
    return v[0]**2 - 3*v[1]**2


def pos(v):
    a, b = v
    if b == 0:
        return a > 0
    if b < 0:
        return a > 0 and norm(v) > 0
    return a >= 0 or norm(v) < 0


def sub(v, w):
    return v[0]-w[0], v[1]-w[1]


def scale(c, v):
    return c*v[0], c*v[1]


unit = [(1, 0)]
for _ in range(240):
    unit.append(mul((2, 1), unit[-1]))


def orbit(j):
    p, q = unit[j]
    M, K = mul((1, 1), unit[j])
    assert M % 2 == K % 2 == 1 and norm((M, K)) == -2
    n = (M+1)*(K+1)//2
    assert n == (p+1)*(p+2*q)
    return M, K, n


def label_test():
    # Enclose the range (4) for every value in the midpoint certificate.
    assert [orbit(j)[-1] for j in range(1, 5)] == [12, 120, 1512, 20482]
    seen = set()
    for a in range(-10, 11):
        for b in range(-10, 11):
            w = a, b
            if a % 2 == b % 2 == 1:  # impossible at either index parity
                continue
            if not (0 < abs(norm(w)) < 8 and pos(sub(w, (1, 1)))):
                continue
            upper = scale(58982400000, (4, 2))
            if pos(sub(scale(8215993768, mul(w, w)), upper)):
                continue
            assert pos(sub(upper, scale(8249090796, mul(w, w))))
            seen.add(w)
    # beta < 8, |beta'| < 3 imply |a|,|b| < 10.
    assert seen == {(2, 1), (3, 2)}
    for j in range(1, 241):
        for w in seen:
            u, v = mul(w, unit[j])
            assert (u % 2 == 0) == (j % 2 == (w == (3, 2)))
            assert norm((u, v)) == norm(w)
    print("surviving labels", sorted(seen))


def thin_test():
    count = 0
    for j in range(12, 241):
        M, K, n = orbit(j)
        for l in range(2, (j-5)//2+1):
            for z in [(1, 0), (1, 1), (3, 1), (1, 2), (5, -1)]:
                X, Y = mul(z, unit[2*l])
                assert X % 2 == 1
                m, r = (M+X)//2, K+Y
                assert pos((2*m*m, -n))
                assert pos((2*m, -r)) == (norm(z) > 0)
                assert norm((2*m-M, r-K)) == norm(z)
                # bmg - d/4, scaled by 4m
                diff = sub(mul((2*m*m, -n), (2*m, -r)), (m*norm(z), 0))
                if l >= 8 and j-2*l >= 16:
                    cap = m*abs(norm(z))
                    assert pos(sub((cap, 0), scale(10**6, diff)))
                    assert pos(sub((cap, 0), scale(-10**6, diff)))
                count += 1
    print("second norms and thin-band comparisons", count)


def count_test():
    total = 0
    for j in (4, 5, 10, 21, 40):
        M, K, n = orbit(j)
        for i in range(3, 15):
            U = 1 << i
            counts = [[0, 0] for _ in range(i)]
            for X in range(U+1, 2*U, 2):
                m = (M+X)//2
                r0 = isqrt(4*m*m//3)
                for side, r in enumerate((r0, r0+1)):
                    assert pos((2*m, -r)) == (side == 0)
                    assert norm((2*m-M, r-K)) % 4 in (1, 2)
                    for e in range(2, i):
                        if not pos(sub((1, 0), scale((1-2*side) << (e-1), (2*m, -r)))):
                            break
                        counts[e][side] += 1
                    total += 1
            for e in range(2, i):
                for c in counts[e]:
                    # Sample discrepancy only. The asymptotic proof is analytic.
                    assert pos((U, (5-c)*(1 << e)))
                    assert pos((-U, (5+c)*(1 << e)))
    print("spacing comparisons of both signs", total)


if __name__ == "__main__":
    label_test()
    thin_test()
    count_test()
