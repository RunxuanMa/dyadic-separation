"""Exact checks of the endpoint and tail identities in FrontTrades.

Enumerate finite affine densities and jumps, including a jump which straddles
the clipping level. For each affine segment enumerate the possible starting
vertices of a profitable secant rather than using the component identity.
"""
from fractions import Fraction as Q
from itertools import product


def verify(values, rate):
    # left values, right values, interval at the final right endpoint removed
    d = Q(0)
    data = []
    atoms = Q(0)
    x = Q(0)
    for i, (jump, slope) in enumerate(zip(values[::2], values[1::2])):
        assert not i or x > 0
        y = min(1, d+jump)
        atoms += y-d
        width = 1 / Q(2+i)
        z = min(1, y+slope*width)
        cut = x if not slope else x+(z-y)/slope
        if x == cut:
            data.append((x, d, y, x+width, Q(0)))
        else:
            data.append((x, d, y, cut, slope))
            if cut < x+width:
                data.append((cut, z, z, x+width, Q(0)))
        x += width
        d = z
    # Extend by a constant. We must count the shadow outside the open window.
    data.append((x, d, d, x+Q(2)/rate, Q(0)))
    length = integral = tail = Q(0)
    for i, (x, d0, d1, end, slope) in enumerate(data):
        # On (x,end), each comparison with a left vertex gives an affine
        # inequality. Any other possible secant is bounded by these and the
        # current slope. Compute the union of profitable pieces.
        if slope > rate:
            tail += slope*(end-x)
            w = end-x
        else:
            w = Q(0)
            for a, v, *_ in data[:i+1]:
                c = d1-v-rate*(x-a)
                if c <= 0:
                    continue
                w = max(w, end-x if slope == rate else
                        min(end-x, c/(rate-slope)))
        length += w
        integral += w*slope
    assert rate*length == atoms+integral
    assert tail <= integral <= Q(1, 4)*d + sum(
        slope*(end-x) for x, _, _, end, slope in data if slope > rate/4)


if __name__ == '__main__':
    count = 0
    for first, j1, k1, j2, k2 in product([Q(0),Q(1),Q(2)],
                                           [Q(0),Q(1,8),Q(4,5)],
                                           [Q(0),Q(1,2),Q(2)],
                                           [Q(0),Q(1,8),Q(4,5)],
                                           [Q(0),Q(1),Q(3)]):
        for rate in [Q(1,8),Q(1,2),Q(1),Q(2),Q(3),Q(50)]:
            verify((Q(0),first,j1,k1,j2,k2),rate)
            count += 1
    print(f"FrontTrades: {count} exact clipped affine checks passed")
