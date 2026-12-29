"""HeightSieve. Quadratic-field, rational residue and signed cut checks."""
from fractions import Fraction as F
from math import gcd
from random import Random

from packet_cuts import grid
from pell_comparison import seeds
from two_limits import s

assert __debug__


def check_seed(b, h, rng):
    D = 3*h*h-b*b
    root = b*pow(h, -1, D) % D
    assert (root*root-3) % D == 0
    J = 2*s/(s*h-b)
    count = total = 0
    for j in [0, 1, 5, 8, 12, 16]:
        M, k, N, E, Z, T, H = grid(b, h, j)
        assert E % (2*k) == Z % (2*k) == H % k == 0
        assert gcd(k, D) == 1 and (k*root-M) % D == 0
        for r in [-19, -3, -1, 1, 2, 4, 17]:
            assert F(12*r*k, D).denominator == D//gcd(D, 12*r)
        err = J*E-F(12*k*k, D)
        assert -4 < err < 4*h+4
        for _ in range(20):
            I = rng.randrange(N)
            II = T*I % N
            P = I+rng.randint(-4*k, 4*k)
            Q = II+rng.randint(-4*k, 4*k)
            # I and II agree modulo M. Use the two lifts in (7).
            a = I//M-II//M-P//M+Q//M
            xp, xq = F(P % M, M), F(Q % M, M)
            yp, yq = F(P % k, k), F(Q % k, k)
            assert abs(a) <= 11
            u = F(I-P, k)
            v = F(II-Q, k)
            assert (u+v+yp+yq).denominator == 1
            assert u-v == F(M, k)*(xq-xp+a)
            assert (F(2*I, k)-yp+yq-F(M, k)*(xq-xp+a)).denominator == 1
            total += 1
        count += 1
    return (D, root), count, total


def cuts(data, delta):
    # Increase only the right boundary of a time window. Include the adjacent
    # walls just as in the wall test. Use doubled midpoints to avoid ties.
    marks, fees, sites, l, J, wall, top = data
    J += delta
    times = sorted({t for n in marks for t in [
        n, n//wall*wall, (n//wall+1)*wall]})
    bounds = sorted({0, top} | {t for n in times for t in [-n, J-n]
                               if 0 < t < top} |
                    {t for n in sites for t in [n, n-l+J] if 0 < t < top})
    res = [0, 0]
    for a, b in zip(bounds, bounds[1:]):
        left, right = -a-b, 2*J-a-b
        P = sum(2*x <= a+b for x in sites)
        R = 2+sum(2*(x-l+J) <= a+b for x in sites)
        assert P <= R
        for mode in range(2):
            state = {P: 0}
            for n in marks:
                if not left < 2*n < right:
                    continue
                ok = [i for i in range(P, R+1)
                      if not mode or ((i == P or left//(2*wall) != n//wall)
                                      and (i == R or right//(2*wall) != n//wall))]
                state = {i: min(cost for u, cost in state.items() if u <= i)
                         +fees[n][i] for i in ok if min(state) <= i}
            res[mode] += (b-a)*min(state.values())
    assert res[0] <= res[1]
    return res


def check_cuts(rng):
    good = 0
    for _ in range(400):
        wall = 200
        top = 8*wall
        J, l = top+76, top+394
        sites = sorted(rng.sample(range(top), 4))
        marks = sorted(i*wall+rng.randrange(1, wall) for i in range(-8, 9))
        first = {0, top, *sites, *[-n for n in marks],
                 *[i*wall for i in range(-11, 12)]}
        second = {J-n for n in marks} | {n-l+J for n in sites} | {
            J+i*wall for i in range(-11, 12)}
        if min(abs(i-j) for i in first for j in second) < 5:
            continue
        fees = {n: [rng.randrange(-4, 8) for _ in range(7)] for n in marks}
        data = marks, fees, sites, l, J, wall, top
        lo, mid, hi = (cuts(data, w) for w in [-2, 0, 2])
        assert all(x+z == 2*y for x, y, z in zip(lo, mid, hi))
        good += 1
    assert good
    return good


if __name__ == "__main__":
    rng = Random(113)
    data = [check_seed(b, h, rng) for b, h in seeds()]
    assert len({a for a, _, _ in data}) == len(data)
    print("seeds, grids, paired residues, signed cut tables:", len(data),
          sum(x for _, x, _ in data), sum(y for _, _, y in data), check_cuts(rng))
