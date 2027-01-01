"""Checks of the finite signed identities in TailMotion and OrderedMarks.

Every chord can have many signs.  We impose the height floor obtained by
reaching the endpoint on a free path, and the lower bound on each real
chord.  This is an intentionally enlarged model.  Membership in it does
not assert geometric realizability.  No limit estimate is tested.
"""
from fractions import Fraction as F
from itertools import accumulate, product
from random import Random


def signed_path(rng):
    n = rng.randint(2, 14)
    u = [0]+[rng.randint(-7, 7) for _ in range(n)]
    d = [b-a for a, b in zip(u, u[1:])]
    width = [rng.randrange(1, 11) for _ in d]
    eps = [F(rng.randrange(-w, w+1, 2), w) for w in width]
    jumps = [0]+[rng.randrange(9) for _ in d[:-1]]+[0]
    v = [0]
    height = 0
    for j, delta in enumerate(d):
        height += abs(delta)
        v.append(max(height, v[-1]+jumps[j]-eps[j]*delta)+rng.randrange(3))
    slack = v[-1]-sum(jumps)+sum(e*z for e, z in zip(eps, d))
    assert slack >= 0
    count = 0
    for a in range(n):
        if not u[a] >= 0 >= u[a+1]:
            continue
        theta = F(-u[a], d[a]) if d[a] else F(0)
        h = u[:a+1]+[0]*(n-a)
        z = sum(e*(t-r) for e, r, t in zip(eps, h, h[1:]))-slack
        # Read the lower endpoint after its jumps, upper before them.
        mixed = (1-theta)*(v[a]+jumps[a])+theta*v[a+1]
        total = sum(jumps[:a+1])
        assert z <= total-mixed
        assert 2*z <= total-(1-theta)*jumps[a]
        # On an empty path the two mean signs on the prefixes differ
        # by at most 2*n_steps divided by the length of the flat chord.
        length = 1000
        bias = rng.randrange(-length, length+1, 2)
        def mean(index):
            return F(bias+sum(e*w for e, w in zip(eps[:index],
                                                  width[:index])),
                     length+sum(width[:index]))
        err = (1-theta)*u[a]*mean(a)+theta*u[a+1]*mean(a+1)
        assert abs(err) <= F(2*width[a]*abs(u[a+1]), length)
        count += 1
    return count


def maximum_choice():
    count = 0
    for n in (4, 5, 6):
        for values in product((-1, 0, 1), repeat=n-1):
            u = (0,)+values
            for w in product((0, 1), repeat=n):
                cum = list(accumulate(a*b for a, b in zip(w, u)))
                hi = max(cum)
                good = [a for a in range(n) if cum[a] == hi and u[a] >= 0
                        and (a == n-1 or u[a+1] <= 0)]
                assert good
                # Bound on the variation retained by the other rows.
                tv = sum(abs(a-b) for a, b in zip(u, u[1:]))
                for a in good:
                    k = (0,)*(a+1)+u[a+1:]
                    tk = sum(abs(b-c) for b, c in zip(k, k[1:]))
                    assert tk+abs(k[-1]-u[-1]) <= tv
                count += 1
    return count


def ranks(rng):
    z = [rng.randrange(-11, 12) for _ in range(18)]
    c = rng.randrange(-11, 12)
    L = [0]+list(accumulate(a-c for a in z))
    step = max(L)-min(L)
    for i in range(len(z)):
        j = i
        while j < len(z) and z[j] == z[i]:
            j += 1
        assert (j-i)*abs(z[i]-c) <= step
    assert bool(step) == any(a != c for a in z)


if __name__ == '__main__':
    rng = Random(16218)
    cuts = sum(signed_path(rng) for _ in range(4500))
    print("interior cuts", cuts, "maximum choices", maximum_choice())
    for _ in range(3000):
        ranks(rng)
    print("ordered profiles", 3000)
