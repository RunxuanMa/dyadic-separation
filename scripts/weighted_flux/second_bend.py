"""Checks for BendingScore and SecondBend. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O.")

# Numerical inequalities of the estimates.
T = F(288676, 10**6)
assert 12*T*T > 1
# (1-2r)^2 - (T-r) has its minimum at 3/8.
assert 1-T-F(9, 16) > 0
assert 2*F(".28867") - F(".272") - F(".005") > F(".300")
assert 12*F(".28867")**2 < 1
assert F(".270")*2 - F(".005") - F(".019") > F(".51")
assert 2*F(".28867") - F(".019") - F(".005") > F(".55")
assert F(".011") > 2*F(".005")
assert F(".274") < F(".281")
# The interval intersection in Section 3 has length >= .04*r before rounding.
for h in [F(".37"), F(".40")]:
    t = 1 - 2*h
    assert min(F(".15"), t-F(".08"))-max(F(".08"), t-F(".15")) >= F(".04")

# Geometric margins for m >= 15000, k/(4m) <= T, w_m=1/sqrt(m).
m0 = 15000
b = F(".135")
rad = F(".0082")
assert rad**2*m0 > 1
assert 2*(b+rad)+10*F(1, m0) < F(".29")
assert 2*T-b+2*rad+10*F(1, m0) < F(".52")
assert F(".52")+2*T-b+2*rad+10*F(1, m0) < 1
assert F(".29")+b+2*rad+10*F(1, m0) < F(".52")
# H(v)=1-sqrt(1-v^2). For Delta<=.01, rho<=.01,
# H'(v)/v <= 1.05 over the entire domain of the step inequalities.
assert F("1.05")**2*(1-F(".01")**2*(1+F(".01")**2)) >= 1
assert F("1.05")/2 < F(".6")
assert 2*F("1.05") <= F("2.1")
assert 2*F(".9")**2+2-F("2.1") > F(".6")*F(".01")
assert F("2.1")+F(".6")*F(".01") < 3
assert 3*F(".01") < 1
print("Verified the spatial, turn, height and width inequalities.")


def grid(m, k, e):
    """Run-length proof for every nearest diagonal on the indicated grid.

    The keys of the runs identify the horizontal displacements. Heights
    are ordered by an integer from 0 to 7 for 0 < rho <= .01. At zero
    all lower small heights agree in both coordinates, and likewise above.
    """
    assert m >= m0
    assert 0 < 4*m*m-3*k*k <= m//10
    # In units of 1/(200m) every comparison with +w_m has integer
    # left side and an integer plus 200 sqrt(m) on the right.
    width = isqrt(40000*m)

    def runs(j):
        rev = 2*j > k
        j0 = min(j, k-j)
        u = 100*j0
        left = u+width
        if u <= 27*m:
            z, w = 58*m, left
            kinds = [(0, 7), (1, 0), (2, 1), (3, 0)]
        else:
            z, w = 104*m, left-27*m
            kinds = [(0, 7), (4, 2), (5, 3), (3, 0)]
        # Each inclusive upper endpoint is in units of 1/(2m).
        bounds = [left//100, (z-w-1)//100, (z+w)//100, 2*m]
        start = (e-j) % 2
        row = []
        for end, (key, height) in zip(bounds, kinds):
            last = end-(end-start) % 2
            assert start <= last
            if rev:
                # Reversing the horizontal displacement swaps keys 0 and 3.
                newkey = 3-key if key in (0, 3) else key+8
                row.append((2*m-last, 2*m-start, newkey, 7-height))
            else:
                row.append((start, last, key, height))
            start = last+2
        if rev:
            row.reverse()
        assert row[0][0] == (e-j) % 2 and row[-1][1] == 2*m-(e-j) % 2
        assert row[0][2] == 0 and row[-1][2] == 3
        assert all(p[1]+2 == q[0] for p, q in zip(row, row[1:]))
        return row

    total = 0
    last = runs(0)
    for j in range(1, k+1):
        row = runs(j)
        for i0, i1, code, h in last:
            for k0, k1, nextcode, hh in row:
                for step in (-1, 1):
                    lo = max(i0+step, k0)
                    hi = min(i1+step, k1)
                    if lo > hi:
                        continue
                    assert (hi-lo) % 2 == 0
                    total += (hi-lo)//2+1
                    assert hh > h or (hh == h and code == nextcode)
                    # When the height gain is small both displacements
                    # must be near the same wall displacement.
                    if h <= 3 and hh <= 3:
                        assert code != 0 and nextcode != 0
                    if h >= 4 and hh >= 4:
                        assert code != 3 and nextcode != 3
        last = row
    # There is one edge across every adjacent pair of abscissas.
    assert total == 2*m*k
    return total


n = sum(grid(m, k, e) for m, k in [(15126, 17466), (15042, 17369)] for e in (0, 1))
print(f"Verified {n:,} diagonal steps by integer runs on two grids, both parities.")
