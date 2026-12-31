
"""Integer checks of the primitive and the work inequality.

The latter only reads two separate terminal multisets in a random field
with the three monotonicities. No switching algorithm is used there.
"""
from random import Random
from track_switch import generate


def primitive(rng):
    # base index i at x=i, top index i at x=i+1/2.
    # projections divided by alpha. Horizontal direction gives 2u.
    N = rng.randint(6, 48)
    U, V, T, W = [rng.choices(range(-7, 8), k=N+1) for _ in range(4)]
    D, E = [], []
    for i in range(N):
        D.append(T[i]+W[i]-U[i]-V[i])
        E.append(-T[i]+W[i]+U[i+1]-V[i+1])
        assert D[i]-E[i] == 2*T[i]-U[i]-U[i+1]+V[i+1]-V[i]

    def h(u):
        return u*u*u-u

    def psi(k):
        return max(0, 4*N-4*abs(k-N))

    Z = [0]*(N+2)
    Y = [0]*(N+1)
    for i in reversed(range(N+1)):
        Z[i] = Z[i+1]+psi(2*i)*h(U[i])
    for i in reversed(range(N)):
        Y[i] = Y[i+1]+psi(2*i+1)*h(T[i])
    for q in (0, 1):
        j = rng.randrange(N)
        P = [0]
        a = []
        for i in range(j, N):
            t, u = T[i], U[i+q]
            P.append(P[-1]+t-u)
            a.append(psi(2*i+1)*(t*t+t*u+u*u-1))
            assert 2*P[-1] == (sum(D[j:i+1])-sum(E[j:i+1])-V[i+1]+V[j]
                                 +(1-2*q)*(U[i+1]-U[j]))
        corr = sum((psi(2*i+1)-psi(2*i+2*q))*h(U[i+q])
                   for i in range(j, N))
        if q == 0:
            corr -= psi(2*N)*h(U[N])
        value = Y[j]-Z[j+q]-corr
        assert value == a[-1]*P[-1]+sum((x-y)*p for x,y,p in
                                         zip(a, a[1:], P[1:]))
        assert abs(value) <= max(map(abs, P))*(abs(a[-1])+sum(
            abs(x-y) for x, y in zip(a, a[1:])))


def terminal(rng):
    r = rng.randint(1, 5)
    n, m = rng.randint(1, 9), rng.randint(1, 6)
    p, q = generate(n, m, r, rng)
    T = 5*r+1
    # Generate A,B in slices of increasing time with H=A-B
    # increasing to the right. Along A and B, their own
    # projections are nondecreasing by the two lower obstacles.
    A, B = {}, {}
    end = 2*T
    for t in range(-T, T+1):
        h = -rng.randint(0, 5)
        for i in range(-end, end+1):
            h += rng.randrange(4) if not rng.randrange(4) else 0
            b = rng.randint(-5, 5) if t == -T else max(
                B.get((t-1, i+1), -99999), A[t-1, i]-h)
            B[t, i] = b
            A[t, i] = b+h
    # A reads p, B reads q=p+t.
    def diff(i, d):
        return A[T, p[i][-1]+d]-A[-T, p[i][0]+d]

    work = sum(diff(i, 0) for i in range(1, n+1)) + sum(
        B[T, q[0][j]-T]-B[-T, q[-1][j]+T] for j in range(1, m+1))
    assert work >= 0
    nonempty = 0
    for d in (-2*r-1, 2*r+1):
        want = sum(max(0, diff(i, 0)-diff(i, d)) for i in range(1,n+1))
        assert want <= work
        nonempty += want > 0
    return nonempty


if __name__ == '__main__':
    rng = Random(94071)
    for _ in range(1000):
        primitive(rng)
    positive = sum(terminal(rng) for _ in range(450))
    assert positive > 0
    print('1000 primitive tests, 900 terminal comparisons,',
          positive, 'with positive costs, OK')
