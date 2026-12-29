"""DensePairs. Independent integer scans of synthetic arcs on Pell grids."""
from bisect import bisect_left, bisect_right
from itertools import islice
from random import Random

from packet_comparison import center
from packet_cuts import grid
from pell_comparison import seeds

assert __debug__


def run(b, h, exponent, rng):
    M, k, N, _, Z, T, H = grid(b, h, exponent)
    D = 3*h*h-b*b
    a = (b-D*(-pow(b-h, -1, h) % h))//h
    U = k//11
    R = N//U

    def res(x):
        return center(x, N)

    def prime(p):
        return (2-a)*p-D*((T*p-res(T*p))//N)

    shifts = [p for p in range(1, U//2) if abs(prime(p)) <= U//2]
    assert shifts
    pa, pb, pc = [rng.choice(shifts) for _ in range(3)]
    # Include a wall, an exact tie in different slots and a time displacement
    # of intermediate size. Slot translates commute with the involution.
    A = M*rng.randrange(1, 2*k)-1
    B = T*A % N
    t = rng.randrange(1, U//2)
    targets = [B, B+Z, B+2*Z+t*T, B+3*Z-t*T]
    motions = [pb, pb, pc, -pc]
    offsets = [0, R//5, R//3, -R//7]
    margin = R+4*U

    def scan(i, da, db, width):
        # The raw time offset u is independent of the slot i.
        origin = A+i*Z+T*da
        Y = targets[i]+T*db
        f = res(T*origin-Y)
        return [u for u in range(offsets[i]-width, offsets[i]+width+1)
                if abs(res(f+T*u)) <= width]

    ref = [scan(i, 0, 0, margin) for i in range(4)]
    # These candidate sets use no enumeration of paired labels.
    walls = [{d for d in range(-2*U, 2*U+1)
              if abs(res(d*Z-(A+i*Z+offsets[i]+targets[i]+Z))) <= 2*margin}
             for i in range(4)]
    near = {(i, j): {d for d in range(-3*U, 3*U+1)
                     if abs(res((j-i)*Z+d*T-targets[j]+targets[i])) <= 2*margin}
            for i in range(4) for j in range(4)}
    counts = [0]*7
    for transform in [lambda p: 0, lambda p: p, prime]:
        da = transform(pa)
        data = []
        for i in range(4):
            db = transform(motions[i])
            assert abs(db) <= U//2
            # Boundary choices from transported reference labels.
            us = [u+db for u in ref[i] if abs(u+db-offsets[i]) <= R and
                  abs(res(T*(A+i*Z+u)-targets[i]+da)) <= R]
            assert us == scan(i, da, db, R)
            counts[0] += len(us)
            data.append(us)
            for shifted in us:
                u = shifted-db
                X = A+i*Z+u
                I = A+i*Z+T*da+shifted
                J = T*X+da+T*db
                assert (I*T-J) % N == (J*T-I) % N == 0
                assert (I-J) % M == 0
                wall = (I+1) % M == 0
                pred = (-da-db in walls[i] and (X+1+da+db) % M == 0)
                assert wall == pred
                counts[1] += wall
                counts[2] += abs(abs(u-offsets[i])-R) <= U
        for i, us in enumerate(data):
            for j, vs in enumerate(data):
                db = transform(motions[j])-transform(motions[i])
                for u in us:
                    for v in vs[bisect_left(vs, u-U):bisect_right(vs, u+U)]:
                        if i == j and u == v:
                            continue
                        d0 = v-u-db
                        assert d0 in near[i, j]
                        assert v-u == d0+db
                        counts[3] += 1
                        counts[4] += v == u
                        counts[5] += (v >= u) != (d0 >= 0)
    counts[6] = sum(map(len, near.values()))
    return counts


def check_joins(rng):
    # Exercise source lengths derived from a far target length v, not U.
    cases = uses = 0
    for b, h in islice(seeds(), 6):
        M, k, N, _, Z, T, H = grid(b, h, 7)
        for m in [3, 7, 13, 29, 53, 97]:
            v = N//m
            size = v//8
            length = 0
            # Independently find a segment covering all target translates.
            while True:
                length += 4*m
                ys = sorted(T*i % N for i in range(length))
                if max(y-x for x, y in zip(ys, ys[1:]+[ys[0]+N])) < size:
                    break
            for _ in range(25):
                x = rng.randrange(N)
                y = rng.randrange(N)
                for i in range(3):
                    for j in range(3):
                        origin = x+i*(2*length)+H+i*Z
                        target = y+(j+2)*size+H+j*Z
                        for part in range(2):
                            a = origin+part*length
                            assert any((T*(a+d)-target) % N < size
                                       for d in range(length))
                        assert any((T*(origin+d)-target) % N < size
                                   and (origin+d+1) % M for d in range(2*length))
                        uses += 1
                cases += 1
    return cases, uses


if __name__ == "__main__":
    rng = Random(110)
    data = [run(b, h, e, rng) for b, h in islice(seeds(), 4)
            for e in [3, 4]]
    counts = list(map(sum, zip(*data)))
    assert min(counts) > 0
    print("grids, hits, walls, radial, close, ties, sign changes, candidates:",
          len(data), *counts)
    print("target tests, joins:", *check_joins(rng))
