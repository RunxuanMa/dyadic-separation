"""Independent integer and exponent checks for the four tangent cases."""
from fractions import Fraction as F
from itertools import product


def reroute():
    # Physical test in half-grid coordinates around the middle.
    # xi means half-grid column. A right-up step increases both indices by one.
    cases = 0
    sides = set()
    for scale in (1, 2, 4):
        R, D = 315*scale, 156*scale
        for d in [R+115*scale, R+272*scale, R+440*scale]:
            qprime = 15*scale
            j0 = -qprime
            i0 = R+j0
            for y in range(d-R, d+R-200*scale+1, 2):
                # y is reachable from the chosen lattice coset
                jstar = (y+d-R)//2
                assert y == R+2*jstar-d
                sides.add((jstar > D)-(jstar < D))
                # Search both choices of the long-row parity
                for long in (0, 1):
                    gam = scale
                    options = [k for k in range(gam, 4*gam+1)
                               if (jstar-k)%2 == long and 2*abs(jstar-k-D) >= gam]
                    assert options
                    for k in options:
                        jturn = jstar-k
                        assert jturn > 0
                        for start in range(d-16*gam, d-5*gam-k+1):
                            assert D < start and jturn < start
                            # Independent forward update. Each part has
                            # constant slope so check both ends and the two
                            # central-strip boundaries if traversed.
                            x, last = i0, j0
                            for end, slope in ((jturn, 1), (start, -1),
                                               (start+k, 1), (d, -1)):
                                assert last < end
                                for j in (last, end, -D, D):
                                    if last <= j <= end:
                                        xx = x+slope*(j-last)
                                        if j <= jturn:
                                            assert xx == R+j
                                        elif j <= D:
                                            assert xx+j == R+2*jturn > R
                                x += (end-last)*slope
                                last = end
                            assert x == y
                            cases += 1
    assert cases > 10000 and sides == {-1, 0, 1}
    print("endpoint reroutes", cases)


def exponents():
    # Each variable stores a power of m. Logs charged only to strict powers.
    count = 0
    worst = -100
    for nu in (F(5001, 10000), F(51, 100), F(2, 3), F(1)):
        zeta = min(F(1, 1000), (nu-F(1, 2))/20)
        for small in (0, 1):
            # a=m^{-t}; powers are piecewise affine convex in t.
            for t in ((zeta, F(1, 6)) if small else (0, zeta)):
                B = zeta+2*t
                A = -1+4*t
                Q = -1+6*t
                Z = max(-nu-3*t, -2+4*t, -4) if small else max(-nu, -2)
                powers = (B+Z, 6*t+Z, 1-2*t+A+Z,
                          1+B+A+Z, 1+Q+Z, 1+2*A-(1-t), F(1, 2)+F(3, 2)*B+Z,
                          B-(1-2*t), A)
                assert max(powers) < 0
                count += len(powers)
                worst = max(worst, max(powers))
    print("outer powers", count, "least margin", -worst)

    # In the central block use the strict little-o at nu=2/3 only
    # for terms free of logarithms at equality.
    assert F(2, 3)-F(1, 2) == F(1, 6)
    assert F(2, 3)+F(1, 2) == F(7, 6)
    assert -F(2, 3)-F(1, 2)+F(1, 6) == -1
    assert -F(5, 2)+F(8, 6) < -1
    assert -F(2, 3)-F(1, 2)+F(3, 400)+F(4, 200) < -1
    assert F(1296, 1515) < F(856, 1000)
    assert F(1296, 2000) < F(8051, 10000)**2


def record_choices():
    # Tangent ranks decrease outwards.  All ranks in the applicable
    # half-line are attainable by retaining only first negative records
    # or inserting a suitable number of left-up steps in the full strip.
    checked = 0
    for width in range(8):
        for steps in product((-1, 0, 1), repeat=width):
            rank = minrank = 0
            first = {}
            for j, delta in enumerate(steps):
                rank += delta
                if rank < minrank:
                    assert delta == -1
                    minrank = rank
                    first[rank] = j
            for p in range(rank, width+2):
                if p < 0:
                    selected = [first[i] for i in range(-1, p-1, -1)]
                    assert selected == sorted(set(selected))
                    assert all(steps[j] == -1 for j in selected)
                    assert sum(steps[j] for j in selected) == p
                else:
                    # = insert p consecutive left-up steps
                    assert p <= width+1
                checked += 1
    print("one-sided rank tests", checked)


if __name__ == "__main__":
    exponents()
    record_choices()
    reroute()
