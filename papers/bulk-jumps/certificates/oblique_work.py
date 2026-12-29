"""Small independent checks for ClippedPorts, OffsetCuts and ObliqueWork.

Only exact arithmetic. The prefix check uses abstract nonnegative flows.
The link test uses rational unit vectors, without certifying an optimal packing.
"""

from fractions import Fraction as Q
from itertools import product


def prefix():
    """Two partial sums with clipped, unequal endpoints, including absent flows."""
    clip = lambda x: min(1, max(-1, x))
    cases = reversals = 0
    values = (-4, -1, 0, 1, 3)
    for left, right in product(product(values, repeat=2), repeat=2):
        vr = abs(right[1] - right[0])
        cr = list(map(clip, right))
        cl = list(map(clip, left))
        for f in product((0, 1, 4), repeat=4):
            l, r = f[:2], f[2:]
            d0 = r[0]-l[0]
            d1 = r[1]-l[1]+d0
            z = max(abs(d0), abs(d1))
            def diff(a, b):
                return sum(u*v-p*q for u, v, p, q in zip(r, b, l, a))
            work, fee = diff(left, right), diff(cl, cr)
            loss = sum(w*max(u-v, 0) for w, u, v in zip(l, left, right))
            # Positive motion of the left masses, computed two ways.
            inc = sum(w*max(v-u, 0) for w, u, v in zip(l, left, right))
            adj = d0*(right[0]-right[1])+d1*right[1]
            assert inc == work - adj + loss
            assert abs(adj) <= z*(vr+abs(right[1]))
            assert fee <= inc + z*(vr+abs(cr[1]))
            if z == 0 and work < 0 < fee:
                reversals += 1
            cases += 1
    assert reversals > 0
    return cases, reversals


def contacts():
    """Boundary signs using arbitrary rational contact bars and balancing forces."""
    points = [(Q(0), Q(0))]
    bars = []
    for index in range(45):
        x = Q((7*index+3) % 9 - 4, 360)
        v = ((1-x*x)/(1+x*x), 2*x/(1+x*x))
        assert sum(t*t for t in v) == 1
        old = points[-1]
        points.append((old[0]+v[0], old[1]+v[1]))
        bars.append((v, Q((11*index+5) % 19, 19)))
    u = [(x-i, y) for i, (x, y) in enumerate(points)]
    def dot(v, w):
        return v[0]*w[0]+v[1]*w[1]
    def force(j):
        v, l = bars[j]
        return v[0]*l, v[1]*l
    def sub(x, y):
        return x[0]-y[0], x[1]-y[1]
    f = [None] + [sub(force(i), force(i-1)) for i in range(1, len(bars))]
    n = 0
    for i in range(1, len(bars)):
        s = t = 0
        for j in range(i, len(bars)):
            if j > i:
                v, l = bars[j-1]
                du = sub(u[j], u[j-1])
                assert dot(v, du) == dot(du, du)/2 == -du[0]
                s += l*dot(du, du)/2
            t += dot(f[j], u[j])
            assert s == dot(force(j), u[j])-dot(force(i-1), u[i])-t
            n += 1
    return n


def scales():
    # r=m^-z, v=m^-w, b=m^-k. Before enforcing v^2/b=o(1)
    # enlarge the b range to [const r^2/v^2, const v] in (2).
    for z in (Q(0), Q(2, 7)):
        for w in (z/2, 2*z/3):
            for k in (w, 2*z-2*w):
                assert k+3*w-1 <= Q(-5, 21)
                assert k+4*w-1 <= Q(-1, 21)
                assert 2*k+2*w-1 <= -Q(1, 7)
                assert 3*k+5*w-2 <= -Q(3, 7)
                assert w+3*k <= 7*z/2
            assert -7*z/4+5*w/2 <= -z/12
            assert -7*z/4+3*w/2-2*w+2*z <= 0
        # First weighted cut at h >= const r^(4/3).
        for y in (z, 4*z/3):
            width_exp = 7*z/4-3*y/4
            assert width_exp <= z
            assert 2*y+width_exp-1 <= -Q(1, 42)
            assert y+2*width_exp <= 3*z
        assert -2+Q(3, 10)+11*z/2 <= -Q(9, 70)
        assert -2+11*z/2 <= -Q(3, 7)
        # Add repeated rectangles only to the bare A^2/U and unit disk terms.
        A, U = -1+2*z, 1-z
        assert 2*A-U+1+z/2 == -2+11*z/2
        for before_z in (A+z, A+z/2, z-U):
            assert before_z+1-2*z <= z
    z = Q(2, 7)
    assert 1-5*z/2 == z
    assert 1-5*z/2-Q(1, 6) == Q(5, 42)
    assert z-Q(1, 6) == Q(5, 42)


if __name__ == "__main__":
    scales()
    print("All exponent endpoints passed.")
    print("Prefix cases and strict clipping reversals:", *prefix())
    print("Exact contact intervals:", contacts())
