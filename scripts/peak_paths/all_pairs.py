"""Integer regression for the joint listing and synchronization in AllPairs."""
from itertools import islice
from math import isqrt
from random import Random

from packet_comparison import center
from packet_cuts import grid
from pell_comparison import seeds

assert __debug__


def trial(b, h, exponent, rng):
    M, k, N, _, Z, T, H = grid(b, h, exponent)
    W = isqrt(k//k.bit_length())
    R = N//W
    D = 3*h*h-b*b
    a = (b-D*(-pow(b-h, -1, h) % h))//h
    assert (T+1 == Z and T*T % N == 1 and T*H % N == H)

    def res(t):
        return center(t, N)

    def prime(t):
        return (2-a)*t-D*((T*t-res(T*t))//N)

    good = [i for i in range(1, 150) if 30*abs(res(T*i)) < N
            and abs(prime(i)) < 90]
    assert good
    counts = [0]*6
    for _ in range(24):
        # Synthetic source and target centers with independent shifts.
        A = rng.randrange(N)
        g = rng.randint(300, 520)
        d0 = rng.randint(g//3, 2*g//3)
        da, dg, dd = (rng.choice(good) for _ in range(3))
        v = N//g
        C = A+d0*Z-v//2
        B = A+g*Z
        arc = 4*R
        first = rng.randrange(-arc+2*W, arc-2*W)
        if _ % 2:
            first = arc-2*W
        lifts = []
        scans = []
        for f in [lambda p: 0, lambda p: p, prime]:
            A1 = A+T*f(da)
            C1 = C+T*(f(da)+f(dd))
            B1 = B+T*(f(da)+f(dg))
            j = g+f(dg)
            assert j > 30 and abs(res(B1-A1-j*Z)) <= W
            # Directly enumerate *all* the near-boundary ranks.
            direct = [d for d in range(-2*g, 2*g+1)
                      if abs(res(A1+d*Z-C1)) <= 2*v]
            assert d0+f(dd) in direct
            scans.append(direct)
            lifts.append((A1, B1, C1, j))
        # Select representatives at inputs only. Test the extrapolated one
        # and its common difference list against the third full scan.
        reps = [min(S, key=lambda d: (abs(res(A1+d*Z-C1)), d))
                for (A1, _, C1, _), S in zip(lifts[:2], scans[:2])]
        reps.append(reps[0]+prime(reps[1]-reps[0]))
        # If the input representatives use distant windings the residual
        # constant in the enlarged box must include the Pell coefficients.
        L = 12*g+2*D
        offsets = {u for u in range(-L, L+1) if abs(res(Z*u)) <= 18*v}
        for (A1, B1, C1, j), ds, rep in zip(lifts, scans, reps):
            assert all(d-rep in offsets for d in ds)
            counts[0] += len(ds)
            # Check the two ends of the time packet, then every incidence
            # to the gap using exact T-images of its source indices.
            Y0 = (A1+first) % N
            X0 = T*Y0 % N
            i0 = rng.randrange(-4, 5)
            n0 = (X0-H-i0*Z) % N
            i1 = rng.randrange(-4, 5)
            n1 = n0+j+i0-i1
            X1 = (H+i1*Z+n1) % N
            Y1 = T*X1 % N
            assert res(Y1-Y0-j*Z) == -(n1-n0)
            assert abs(res(Y1-(A1+j*Z))) < arc-W
            assert abs(res(Y1-B1)) < arc-W
            for i in [-3, 0, 2, 4]:
                for n in range(n0-2, n1+3):
                    I = (H+i*Z+n) % N
                    Y = T*I % N
                    d = i-i0+n-n0
                    assert res(Y-Y0-d*Z) == -(n-n0)
                    counts[1] += 1
                    if not 0 < res(Y-C1) < v:
                        continue
                    counts[2] += 1
                    assert d in ds
                    if not 0 <= d <= j:
                        counts[3] += 1
                    exact = A1+d*Z
                    # An unsynchronized origin in the same class can miss.
                    displaced = exact-R
                    counts[4] += abs(res(Y-displaced)) > arc
                    assert abs(res(Y-exact)) < arc
                    for ip in [-1, 0, 3]:
                        actual_time = (Y-H-ip*Z) % N
                        adjusted = exact+5*Z
                        trial_time = (adjusted-H-(ip+5)*Z) % N
                        assert abs(res(actual_time-trial_time)) < arc
                        counts[5] += 1
    return counts


if __name__ == "__main__":
    rng = Random(112)
    data = [trial(b, h, e, rng) for b, h in islice(seeds(), 5)
            for e in [17, 19, 21]]
    sums = list(map(sum, zip(*data)))
    assert min(sums) > 0
    print("grids, listed, source tests, gap hits, outside ranks, misses, lifts:",
          len(data), *sums)
