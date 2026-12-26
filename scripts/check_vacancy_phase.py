"""Exact arithmetic checks for papers/square/VacancyPhase.md.

The finite checks concern the two explicit constructions. Compactness,
the bounds on arbitrary movements and the passage to the limit are analytic.
"""
from fractions import Fraction as F

assert __debug__
s_lo, s_hi = F(17320508, 10**7), F(17320509, 10**7)
assert s_lo**2 < 3 < s_hi**2
z_lo, z_hi = 1 / s_hi, 1 / s_lo
w_lo, w_hi = 1 - z_hi, 1 - z_lo
length_lo, length_hi = 5 * w_lo - 2, 5 * w_hi - 2
assert length_lo > 0
for j in range(1, 5):
    i = int(j * w_lo)
    assert i + length_hi < j * w_lo < j * w_hi < i + 1 - length_hi

assert z_hi / 2 < w_lo < w_hi < F(1, 2)
assert 11 * (F(2, 3) - z_lo) < 1
assert F(57, 10) * (F(3, 4) - z_lo) < 1
light_min, light_max = (3-5*z_hi) / 4, (3-5*z_lo) / 4
heavy_min, heavy_max = (3-3*z_hi) / 4, (3-3*z_lo) / 4
assert 0 < light_min < light_max < heavy_min < heavy_max < F(1, 2)
assert max(1-2*heavy_min, heavy_max+light_max) < w_lo
assert heavy_max+light_max < 1-2*heavy_max
assert 1-s_hi*length_hi/4 > 0
mu_max = (1-s_lo*length_lo/4)*4/(4*w_lo-1) + s_hi
assert mu_max < F(7241, 1000)
print(f"Upper limit on center gain < {mu_max.numerator * 10**6 // mu_max.denominator + 1}/1000000")


def check(k, u, offset):
    M = 3 * u
    N = 2 * M * k
    j = k//2 + offset
    i = M//2 + ((M//2 + j) % 2)
    assert k*k-M*u == 1 and M % 2 and k % 2 == 0
    assert i+j == 2*((i+j)//2) and abs(2*i-M) == 1
    # The phase, in units of 1/N, increases by one along positive slopes.
    def phase(i, j):
        return (k*k*i - M*u*j) % N
    holes = sorted({phase(a*i, b*j) for a in (1, -1) for b in (1, -1)})
    assert len(holes) == 4 and 0 not in holes
    if offset:
        # The closest pair has mass 1/6 each. The others have 1/3.
        gap, p = min(((x-y) % N, y) for x in holes for y in holes if x != y)
        light = {p, (p+gap) % N}
        mass = {x: F(1 if x in light else 2, 6) for x in holes}
        a, w = F(11), F(2, 3)
    else:
        mass = {x: F(1, 4) for x in holes}
        a, w = F(57, 10), F(3, 4)
    assert sum(mass.values()) == 1
    assert all(mass[x] == mass[-x % N] for x in mass)
    # Every nonempty arc can start at its first included phase.
    step = 2*k*k
    assert max(sum(mass[y] for y in holes if (y-x) % N <= step)
               for x in holes) <= w
    assert (1-a*(w-F(step, N))) * N > a
    # For finite samples, |U| and |V| are at most a*(2v-1).
    # Here 2v-1 < 3/(4k^2-3), and B < 2v-1.
    assert a * F(3, 4*k*k-3) < F(1, 20)
    assert M > F(3, 2)*k and 2*k > M
    # Other pairs have a component at least min(3v, 2h) > 3/2.
    assert (2*M)**2 * 4 > 9 * (M*M+k*k)
    assert 1+F(1, 20*N) < F(3, 2)-F(2, 20)
    if k <= 362:
        # Direct phase increments on the entire reflected grid, with
        # integer heights scaled by 12*N/a. Holes are never sampled.
        def height(x):
            return 12*x - sum(units[y] for y in holes if y < x)
        units = {x: int(12*N*mass[x]) for x in holes}
        values = [height(x) for x in range(N)]
        holes = set(holes)
        for x in range(N):
            if x in holes:
                continue
            assert values[x] == -values[-x % N]
            if (x+1) % N not in holes:
                assert values[(x+1) % N]-values[x] == 12
            if (x+step) % N not in holes:
                assert values[(x+step) % N]-values[x] >= 12*step - int(12*N*w)


k, u = 2, 1
for r in range(1, 21):
    k, u = 7*k+12*u, 4*k+7*u
    for offset in (0, 2):
        check(k, u, offset)
print("Both placements passed for 20 Pell parameters, including full phase checks for k=26 and 362.")
