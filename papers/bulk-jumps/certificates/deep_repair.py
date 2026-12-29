"""Integer and rational checks for MovingSquares, EvenRoutes and DeepRepair.

Exercises seam parity, the independent longest levels of the two fans, and
the three turns by a wall. Estimates for general scales are proved in the text.
"""
from fractions import Fraction as Q
from itertools import product


def join(d, z, left, right):
    # Rows are time indices, columns are half-steps. Both arms are listed
    # from their own endpoint toward the middle. Signs use forward time.
    assert (d+z) % 4 == (d-z) % 4 == 0
    assert len(left) == len(right)
    k = len(left)-1
    prefix = [(-(-1)**(k-i), w) for i, w in enumerate(left)]
    suffix = [((-1)**(k-i), right[i]) for i in range(k, -1, -1)]
    free = d - sum(left) - sum(right)
    shift = z - sum(sign*w for sign, w in prefix+suffix)
    assert (free+shift) % 4 == (free-shift) % 4 == 0
    path = prefix+[(1, (free+shift)//2), (-1, (free-shift)//2)]+suffix
    t, x = 0, 0
    turns, lines = [], []
    for j, (sign, length) in enumerate(path):
        assert length > 0 and length % 2 == 0
        if j:
            assert sign == -path[j-1][0]
            turns.append(t)
        lines.append(x-sign*t)
        t += length
        x += sign*length
    assert (t, x) == (d, z)
    return turns, lines


def fan_checks():
    b = 10
    count = 0
    for d in range(200*b, 1600*b+1, 62):
        k = (d//(100*b)).bit_length()-1
        starts = [b*2**i for i in range(k+1)]
        for z in [0, -d//4, d//4, 2, -2]:
            z += (-d-z) % 4
            if abs(z)*4 > d:
                continue
            for end in (0, 1):
                for j, w in enumerate(starts):
                    sets = [set(), set(), set()]
                    samples = 0
                    for number in range(w, 6*w//5+1, 2):
                        sides = [starts.copy(), starts.copy()]
                        sides[end][j] = number
                        turns, lines = join(d, z, *sides)
                        idx = j if end == 0 else len(turns)-1-j
                        nxt = idx+1 if end == 0 else idx
                        sets[0].add(turns[idx])
                        sets[1].add(lines[nxt])
                        sets[2].add(turns[k+1])
                        samples += 1
                        count += 1
                    assert len(sets[0]) == len(sets[1]) == samples
                    if j == k:
                        assert len(sets[2]) == samples
    return count


def parity_checks():
    count = 0
    # If just one parity is wrong, the first two steps are +,-.
    for d in range(100, 401, 2):
        for z in range(-24, 25, 2):
            skip = 0 if (d+z) % 4 == 0 else 2
            assert (d-skip-z) % 4 == (d-skip+z) % 4 == 0
            count += 1
        for start, sign in product(range(0, 22, 2), (-1, 1)):
            for a in range(-20, 21, 2):
                y = a + (d+start-a) % 4
                p = (d+sign*(y-start))//2
                q = d-p
                turns1, turns2, lines = set(), set(), set()
                for q1 in range(2, q, 2):
                    q2 = q-q1
                    x1, t1 = start-sign*q1, q1
                    x2, t2 = x1+sign*p, q1+p
                    assert t2+q2 == d and x2-sign*q2 == y
                    assert not (t1 % 2 or t2 % 2)
                    assert x1-sign*t1 == x2-sign*t2
                    turns1.add(t1)
                    turns2.add(t2)
                    lines.add(x1-sign*t1)
                    count += 1
                assert len(lines) == len(turns1) == len(turns2) == q//2-1
    return count


def powers():
    # epsilon = m^-e, r = m^-v. Maxima of affine exponents occur at vertices.
    for e, v in [(Q(0), Q(0)), (Q(1, 6), Q(1, 6)), (Q(1, 6), Q(1, 3))]:
        D = Q(1, 2)-Q(3, 2)*(e+v)
        assert D+Q(1, 100)+v < 1-2*e
        assert 2*D+3*v+e == 1-2*e
        assert D+Q(26, 100) <= 1-2*e-Q(24, 100)
        assert D+Q(26, 100)-1 < -Q(22, 100)
        assert e < Q(22, 100)
        assert D-1+4*e < -e
    assert 3*Q(59, 100)*Q(51, 100) < Q(91, 100)
    assert 2*(104+2) < Q(1, 100)*10**5
    assert 3*Q(131, 100) < 5
    assert 2*(11+12) == 46


if __name__ == "__main__":
    powers()
    print(f"{fan_checks()} fan paths, {parity_checks()} parity and wall paths, powers OK")
