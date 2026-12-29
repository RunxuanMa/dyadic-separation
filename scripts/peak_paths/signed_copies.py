"""Integer and quadratic field checks for SignedCopies.md."""
from itertools import combinations_with_replacement, islice, product
from pell_comparison import seeds, thin
from two_limits import R, s, frac

assert __debug__


def coeffs(i, h, q, p, c):
    """2B_i = a H + b N/2."""
    if 4*i < h:
        return 4*i+2+q+2*h, -c-2*p
    return 4*i+2-q-4*h, c+4*p


def grid(b, h):
    q = b-h
    p = -pow(q, -1, h) % h
    c = (1+p*q)//h
    M, k = b, h
    indices = sorted({0, 1, h//4-1, h//4, h//4+1, h//2-1})
    count = 0
    for _ in range(16):
        M, k = 2*M+3*k, M+2*k
        H, N = k*pow(k, -1, M), 2*M*k
        Z, T = 2*H, 2*H-1
        E = h*Z-p*N
        assert E > 0 and (T*H-H) % N == 0
        R2 = c*N-q*Z-2*E
        assert 0 < R2 < E
        B = {}
        for i in indices:
            x2 = R2 if 4*i < h else 2*E-R2
            B[i] = (2*i+1)*Z-x2//2
            ai, bi = coeffs(i, h, q, p, c)
            assert ai % 2 and (bi-c) % 2 == 0
            assert x2 % 2 == 0 and B[i] == ai*H+bi*(N//2)
            assert B[i] % k == (B[i]-ai) % M == 0
        for i, j, sign in product(indices, indices, (1, -1)):
            ai, bi = coeffs(i, h, q, p, c)
            aj, bj = coeffs(j, h, q, p, c)
            u, v = (aj-sign*ai)//2, (bj-sign*bi)//2
            offset2 = B[j]-sign*B[i]
            assert offset2 == 2*u*H+v*N
            m = B[i]//2+7*k+5
            n = (B[j]-1+sign*(2*m+1-B[i]))//2
            assert n == (m if sign > 0 else -1-m)+u*H+v*(N//2)
            assert 2*m+1-B[i] == sign*(2*n+1-B[j])
            assert (T*offset2-offset2) % N == 0
            count += 1
    return count


def transport(b, h):
    """Check reflection and the signed sawtooth cost around each step."""
    q = b-h
    p = -pow(q, -1, h) % h
    c = (1+p*q)//h
    e = (h*s-b)/(3*h*h-b*b)
    z = (p+e)/h
    assert c-q*z == (1+s)*e
    r = h//2
    # The limiting doubled origins are measured in N units.
    origins = [(2*i+1)*z-e*(R if 4*i < h else 1-R) for i in range(r)]
    count = 0
    for i, j, sign in product(range(r), range(r), (1, -1)):
        ai, bi = coeffs(i, h, q, p, c)
        aj, bj = coeffs(j, h, q, p, c)
        u, v = (aj-sign*ai)//2, (bj-sign*bi)//2
        t = sign*origins[i]
        assert origins[j] == t+u*z+v
        # Reflection sends a step t -> t+z to -t-z -> -t.
        for l in range(min(0, u), max(0, u)):
            x = t+l*z
            assert frac(x) != 0 and frac(x+z) != 0
            assert frac(x)+frac(x+z)+frac(-x-z)+frac(-x) == 2
            count += 1
    return count


def prefixes():
    count = 0
    for length in range(1, 6):
        for a in product(range(-2, 3), repeat=length):
            g = max(2*sum(a[:i])-sum(a) for i in range(length+1))
            assert g >= 0
            polar = sum(a) == 0 and all(sum(a[:i]) <= 0 for i in range(length))
            assert (g == 0) == polar
            # Exact support on the ordered box [-3,3].
            mx = -10**6
            for x in combinations_with_replacement(range(-3, 4), length):
                value = sum(i*j for i, j in zip(a, reversed(x)))
                mx = max(mx, value)
                count += 1
            assert mx == 3*g
    return count


if __name__ == "__main__":
    cases = sorted(set(seeds()).union(islice(thin(), 10)))
    print(len(cases)*16, "Pell grids,", sum(grid(*u) for u in cases), "signed transfers")
    print(sum(transport(*u) for u in cases if u[1] <= 16), "exact horizontal steps")
    print(prefixes(), "ordered vectors")
