"""Tests for TipBalance. These do not assert a global jump or solve loads."""
from fractions import Fraction as Q
from itertools import product


def powers(nu):
    # All entries in each bound are affine in nu, so check the closed endpoints.
    lam = Q(11, 96)
    eta = (nu-Q(5, 32))/4
    z = eta/100
    M, P, X, H = -nu, -1+z, 1+z, -Q(4, 7)
    assert 8*z+P < M
    assert -3+X < -1+M
    shear = -2+(1+X-1+M)/2
    body = [M+H-3*lam, M-1]
    small = [p-Q(1, 2) for p in [M-3*lam, P+4*lam, H]]
    middle = [p+4*z for p in [M-Q(27, 32), P-Q(1, 20),
                                 (M-2+lam)/2, (P-2+8*lam)/2, -3]]
    large = [M-1+8*z, (M-2+12*z)/2, (-3+10*z)/2]
    all_powers = [shear, M-1]+body+small+middle+large
    assert max(all_powers) <= -1-3*eta
    print('nu', nu, 'eta', eta, 'largest exponent', max(all_powers))


def rows():
    # Two average sites on each wing. Two edges per transition.
    # A gap has q=0 and arbitrary signed displacement difference.
    # With contacts only, q may have arbitrarily large common part.
    cnt = [0, 0]
    for u in product(range(-2, 3), repeat=7):
        left, right = u[0]+u[1], u[5]+u[6]  # twice the means
        c = max(right, 0)+min(left, 0)  # twice the shift
        inc = [u[j+1]-u[j] for j in range(6)]
        loss = [max(-v, 0) for v in inc]
        for extra_gap in (False, True):
            q = [0 if d > 0 or (extra_gap and j == 3) else (5*j+3) % 7 + 1
                 for j, d in enumerate(inc)]
            full = 0 not in q
            if full:
                assert right <= c <= left
                q = [10**9+x for x in q]
            Z = max(q)-min(q)
            adverse = sum(q[j]*max(0, sign*(u[j]+u[j+1]-c))
                          for j, sign in [(1, -1), (2, -1), (3, 1), (4, 1)])
            # Four edges, twice the means. Check a coarse version of (11).
            assert adverse <= 4*Z*(max(right, 0)+max(-left, 0)+abs(c)) + 8*sum(
                (f+Z)*d for f, d in zip(q, loss))
            cnt[int(full)] += 1
    assert all(cnt)
    print('rows with gaps', cnt[0], 'full rows', cnt[1])


def product_rule():
    # Direct rational evaluation of (12) in both edge orientations.
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    for p in range(-5, 6):
        for den in range(1, 6):
            d = (Q(den**2-p**2, den**2+p**2), Q(2*p*den, den**2+p**2))
            for r in [(1, 0), (0, 1), (Q(-3, 5), Q(4, 5))]:
                delta = [a-b for a, b in zip(d, r)]
                for i, j, a, b in product(range(-1, 2), repeat=4):
                    start = (1-i, -4)
                    end = (1+delta[0]-j, -4+delta[1])
                    raw = b*dot(d, end)-a*dot(d, start)
                    main = (a+b)*dot(delta, delta)/4
                    shifted = -(a+b)*d[0]*(j-i)/2
                    cross = (b-a)*(dot(d, start)+dot(d, end))/2
                    assert raw == main+shifted+cross
    print('edge identity ok')


if __name__ == '__main__':
    for value in [Q(5, 32), Q(1, 6)]:
        powers(value)
    rows()
    product_rule()
