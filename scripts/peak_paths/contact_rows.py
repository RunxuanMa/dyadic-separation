"""Finite integer checks for ContactRows. No packing optimum is presumed."""

from itertools import islice, product
from random import Random

from pell_comparison import thin

assert __debug__


def reflection():
    rng = Random(804)
    count = 0
    for b, h in islice(thin(), 10):
        M, k = b, h
        for _ in range(9):
            M, k = 2*M+3*k, M+2*k
            N = 2*M*k
            T = 2*k*pow(k, -1, M)-1
            assert (T*T-1) % N == 0

            def fold(v):
                return min(v % (2*M), -v % (2*M)), min(v % (2*k), -v % (2*k))

            for m, j in product(range(1, 13), range(-5, 7)):
                C = rng.randrange(N)
                Cr = (-1-C-(m-1)*T) % N
                for i in range(m+1):
                    I = (C+(i-1)*T+j) % N
                    Ir = (Cr+(m-i-1)*T+1-j) % N
                    p, pr = T*I % N, T*Ir % N
                    assert (p+pr+1) % N == 0
                    assert (p-T*C-j*T-i+1) % N == 0
                    assert fold(I) == fold(p) == fold(pr+1)
                    assert fold(I+T) == fold(p+1) == fold(pr)
                    count += 1
    return count


def signed_steps():
    rng = Random(9191)
    count = 0
    for m in range(1, 17):
        for _ in range(300):
            u, v = ((0, *(rng.randrange(31) for i in range(m)), 30)
                    for _ in range(2))
            z = [rng.randint(-200, 200) for i in range(m+1)]
            a = [u[i+1]-u[i] for i in range(m+1)]
            b = [v[i+1]-v[i] for i in range(m+1)]
            # Scale the requirements by m+1. Here A=30 and theta'=1.
            d = [(m+1)*(y*(30-y)+(y-x)**2)-2*30**2*w
                 for x, y, w in zip(a, b, z, strict=True)]
            g = [a[i-1]-a[i] for i in range(1, m+1)]
            linear = sum(g[i-1]*(v[i]-u[i]) for i in range(1, m+1))
            assert sum(d) == -(m+1)*(sum(x*x for x in a)-900+2*linear)-1800*sum(z)
            # Zero-sum corrections and their reflection on vertices.
            cum = [0]
            for value in d:
                cum.append(cum[-1]+(m+1)*value-sum(d))
            assert cum[-1] == 0
            h = [-x for x in reversed(cum)]
            for i in range(m+1):
                assert h[i+1]-h[i] == (m+1)*d[m-i]-sum(d)
            count += 1
    return count


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def normals():
    rng = Random(528)
    count = 0
    for _ in range(6500):
        a, b = ((rng.randrange(1, 50), rng.randrange(-60, 1)) for _ in range(2))
        c = -a[1]-b[1], a[0]+b[0]
        assert dot(a, c) == -dot(b, c)
        l, r = rng.randrange(1000), rng.randrange(1000)
        assert 2*(l*dot(a, c)-r*dot(b, c)) == (l+r)*(dot(a, c)-dot(b, c))
        for sign in (-1, 1):
            v = sign*rng.randrange(1, 100)
            p, q = [(x+v*y) for x, y in zip(a, c, strict=True)], [
                (x-v*y) for x, y in zip(b, c, strict=True)]
            assert dot(p, p)-dot(a, a) == dot(q, q)-dot(b, b)
            assert dot(p, p)-dot(a, a) == v*v*dot(c, c)+v*(dot(a, c)-dot(b, c))
            count += 1
    return count


def paths():
    rng = Random(498)
    count = 0
    for _ in range(4000):
        m, r = rng.randrange(1, 10), rng.randrange(2, 13)
        adj = {(i, j): [] for j in range(r) for i in range(m)}
        d = dict.fromkeys(adj, 0)
        for (i, j), out in adj.items():
            for w in ((i, j+1), (i+1, j+1)):
                if w in adj and rng.randrange(3) == 0:
                    amount = rng.randrange(1, 55)
                    out.append(w)
                    d[i, j] += amount
                    d[w] -= amount
        assert sum(d.values()) == 0
        for v in adj:
            if d[v] > 0:
                while adj[v]:
                    v = adj[v][0]
                assert d[v] < 0
                count += 1
    return count


if __name__ == "__main__":
    print("reflected steps", reflection())
    print("signed linearizations", signed_steps())
    print("normal moves", normals())
    print("paths from positive sources", paths())
