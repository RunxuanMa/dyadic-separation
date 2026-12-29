"""Finite counterexample checks for RecordWork and LevelWork, independent of
the analytic inputs on lattice matching, clearance and actual equilibrium."""
from fractions import Fraction as F
from itertools import product


def gate(a, k, i):
    return min(a[i:k + 1]) if i <= k else max(a[k:i + 1])


def truth_tables(width):
    n = 0
    for a in product(range(3), repeat=width):
        for k in range(width):
            t = [gate(a, k, i) for i in range(width)]
            assert t[k] == a[k]
            for i in range(1, width):
                assert 0 <= t[i]-t[i-1] <= max(0, a[i]-a[i-1])
                if t[i] > t[i-1]:
                    assert a[i-1] <= t[i-1] < t[i] <= a[i]
                n += 1
    return n


def check_levels(w):
    # Two independent families of binary columns, increasing with row number.
    # Use the triangular set q,p>=0, q+p<w and every possible forcing set.
    cells = [(x, y) for x in range(w) for y in range(w-x)]
    index = {pt: i for i, pt in enumerate(cells)}
    n = 0
    for c in product(range(w+1), repeat=2*w):
        a = [[int(j >= x) for x in c[:w]] for j in range(w)]
        b = [[int(j >= x) for x in c[w:]] for j in range(w)]
        candidates = [(x, y) for x, y in cells if a[x+y][x] and b[x+y][y]]
        terms = [[gate(a[x+y], i, x) & gate(b[x+y], j, y)
                  for x, y in cells] for i, j in candidates]
        for mask in range(1 << len(candidates)):
            active = [k for k in range(len(candidates)) if mask >> k & 1]
            z = [int(any(terms[k][i] for k in active)) for i in range(len(cells))]
            assert all(z[index[candidates[k]]] for k in active)
            for i, (x, y) in enumerate(cells):
                j = x+y
                if not a[j][x] and not b[j][y]:
                    if all(candidates[k][0] > x or candidates[k][1] > y for k in active):
                        assert z[i] == 0
                if j+1 < w:
                    assert z[i] <= z[index[x+1, y]]
                    assert z[i] <= z[index[x, y+1]]
                if x:
                    dz = z[i] - z[index[x-1, y+1]]
                    if dz > 0:
                        assert a[j][x] and not a[j][x-1]
                    if dz < 0:
                        assert b[j][y+1] and not b[j][y]
            n += 1
    return n


def check_power():
    # r=m^(-u). Endpoints suffice since each difference is affine on [0,1/4].
    for u in [F(0), F(1, 4)]:
        R = 1-u
        B = u + F(1, 200)
        w = F(1, 3)
        A = 2*u-1
        rate = F(1, 12)
        assert B+w < R-rate
        assert B-w < -F(1, 16)
        assert 2*B < R
        assert A+R-2*w < 0
        assert A*2 <= -1
        for h in [0, rate]:
            assert A+h+3*u-2 < -1-F(1, 16)
            assert 2*A+h+B-R < -1-F(1, 16)
            assert 2*A+2*h-R < -1-F(1, 16)
        assert B+A < 0 and -1+3*u < 0
        assert F(1, 200) + 8*u/3 - R <= -F(1, 14)
        assert 2*(-1+u/3) + R == -1-u/3


def crossing():
    n = 0
    # Enlarge the set of possible projected slopes into the interval [1/2,2].
    # The one-sided increment can be anything in [0,max(0,H1-H0)].
    for t, u, v, a, b, k in product(range(-3, 4), range(-3, 4), range(3),
                                   range(6), range(6), [F(1, 2), F(1), F(2)]):
        x, y, p = F(t, 3), F(u, 3), F(v, 4)
        left, right = F(a, 5), F(b, 5)
        slope = x/k
        upper = max(0, right**2 * (4+y+x+p) - left**2 * (4+y))
        # Concavity in the realized increment gives the interval from its ends.
        assert slope*upper >= upper**2/8 - 500*(p**2 + (left-right)**2)
        n += 1
    return n


def work_identity():
    n = 0
    for chi_l, chi_r, dx_l, dx_r, v_l, v_r, wl, wr in product(range(-1, 2), repeat=8):
        for a in [F(4, 5), F(1)]:
            b = v_r-v_l
            direct = b*(chi_r*wr-chi_l*wl) - a*(dx_r*v_r*wr-dx_l*v_l*wl)
            parts = (2*(chi_r+chi_l)*b*(wr-wl)
                     -a*(dx_r+dx_l)*(v_r+v_l)*(wr-wl)
                     +(wr+wl)*b*(2*(chi_r-chi_l)-a*(dx_r+dx_l))
                     -2*a*(v_r*wr+v_l*wl)*(dx_r-dx_l))
            assert 4 * direct == parts
            n += 1
    return n


if __name__ == "__main__":
    check_power()
    print("powers OK", truth_tables(7), "row gates", check_levels(3), "level sets",
          crossing(), "masked contacts", work_identity(), "work identities")
