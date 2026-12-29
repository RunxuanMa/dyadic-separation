"""Integer and Q(sqrt(3)) regression for the three paired comparisons."""
from itertools import islice
from math import isqrt
from random import Random

from pell_comparison import seeds
from two_limits import Q, d as alpha

assert __debug__


def center(v, n):
    return (v+n//2) % n-n//2


def check(b, h, steps, rng):
    D = 3*h*h-b*b
    p = -pow(b-h, -1, h) % h
    a = (b-D*p)//h
    assert a*h == b-D*p
    M, k = b, h
    for _ in range(steps):
        M, k = 2*M+3*k, M+2*k
    N = 2*M*k
    T = 2*k*pow(k, -1, M)-1
    assert T*T % N == 1 and T % M == 1
    W = isqrt(k//k.bit_length())
    assert W > 100*D
    # Use positive and reflected angular displacements in small common lifts.
    choices = []
    while len(choices) < 18:
        v = rng.randrange(-W, W+1)
        r = center(T*v, N)
        if 100*abs(r) < N:
            choices.append((v, (T*v-r)//N))
    # The third and fourth entries test ties and windings, including -signs.
    checks = incidences = walls = rhs = ties = bins = 0
    for _ in range(40):
        (x, u), (y, v) = rng.sample(choices, 2)
        w = [x, y, x-y, -x, 0]
        wind = [u, v, u-v, -u, 0]
        w3 = [(2-a)*s-D*n for s, n in zip(w, wind)]
        assert w3[2] == w3[0]-w3[1] and w3[3] == -w3[0]
        assert all(center(T*s, N) == T*s-N*n for s, n in zip(w, wind))
        assert max(map(abs, w3)) <= W
        p1 = [rng.randrange(-W, W+1) for i in w[:-1]]+[0]
        p2 = [i+j for i, j in zip(p1, w)]
        p3 = [i+j for i, j in zip(p1, w3)]
        for i, j in [(0, 1), (1, 2), (0, 3), (2, 4), (4, 1), (4, 4)]:
            X = rng.randrange(N)
            # In the reflected tie case arrange that the physical wall is hit.
            if (i, j) == (0, 3):
                X = (X-(X+1+p1[i]+p1[j]) % M) % N
            mat = []
            for P in (p1, p2, p3):
                I, J = X+T*P[i]+P[j], T*X+P[i]+T*P[j]
                assert (T*I-J) % N == (T*J-I) % N == 0
                assert (I-T*P[i]-P[j]) % N == X
                assert (J-T*P[j]-P[i]) % N == T*X % N
                assert (I+1) % M == (X+1+P[i]+P[j]) % M == (J+1) % M
                if (i, j) == (0, 3):
                    assert (I+1) % M == 0
                    walls += 1
                mat.append((I, J))
                incidences += 1
            for t in (0, 1):
                delta, delta3 = [center(row[t]-mat[0][t], N) for row in mat[1:]]
                err = Q(delta)-alpha*delta3
                assert -4*W <= err <= 4*W
                rhs += 1
                # Control an order comparison in one 1.01 bin as in the proof.
                base = max(10*k, 101*abs(delta))
                for sign in (-1, 1):
                    v1, v2, v3 = base, base+sign*delta, base+sign*delta3
                    assert 100*max(v1, v2) <= 101*min(v1, v2)
                    assert v2 <= 2*v3 and v3 <= 2*v2
                    bins += 1
            checks += 1
        for coeff in [(1,-1,-1,0,0), (1,0,0,1,0), (3,-2,-2,1,0)]:
            a1, a2, a3 = [sum(c*x for c, x in zip(coeff, P))
                          for P in (p1, p2, p3)]
            assert a1 == a2 == a3
            ties += 1
    return checks, incidences, walls, rhs, ties, bins


if __name__ == "__main__":
    rng = Random(106)
    results = [check(b, h, steps, rng) for b, h in islice(seeds(), 8)
               for steps in [20, 23]]
    print("grids, triples, incidences, wall equalities, right sides, "
          "ties, bins:", len(results), *map(sum, zip(*results)))
