"""Independent finite checks for FrontTiles, FrontReplay, HeightTangents.
No numerical test claims to establish a limit or the scoring argument.
"""
from itertools import product
from math import sqrt
import numpy as np


def suffix_test():
    n = 0
    for middle in product(range(5), repeat=7):
        p = (4,) + middle + (0,)
        r = tuple(max(p[i:]) for i in range(len(p)))
        diff = lambda a: [x-y for x, y in zip(a, a[1:])]
        up = sum(max(0, -d) for d in diff(p))
        assert all(0 <= c <= max(0, d) for c, d in zip(diff(r), diff(p)))
        loss = sum(d*d for d in diff(p))-sum(c*c for c in diff(r))
        assert 0 <= loss <= 12*up
        # Clock position changes by one unit per half-row.
        # To the far left the terminal trace is high, elsewhere its bound
        # uses only the forward propagation of the sample, never a suffix.
        for lead in [8, 9]:
            for i in range(len(p)):
                k = next(k for k in range(i, len(p)) if p[k] == r[i])
                # rightmost descendants of the i-th seed are reached by k
                assert abs(2*i+lead-2*k) <= lead
                # any uncovered point must be to the left of the trace
                assert 2*k-lead <= lead
        n += 1
    return n


def geometry(phase, reflected):
    # Integer X in units of a half-cell. Nonuniform alternating use / filler.
    lengths = [13, 1, 9, 15, 8, 3, 2, 5]
    fan_count = [0, 3, 4, 1, 1, 1, 1, 5]
    m = 2600
    g = 1/m
    width = 1.32006*g*g/2
    alpha = sqrt(3)/2
    elapsed = 0
    high_fan = set()
    prev = None
    # A finite fast table with repeated extrema, moving shoulders and
    # intermediate levels. It evolves by actual cone dilation.
    table = np.zeros(21, dtype=int)
    table[:2] = 96
    table[3:7] = [8, 48, 28, 70]
    table[9] = 33
    tested = 0
    for stage, (length, k) in enumerate(zip(lengths, fan_count)):
        rank = None
        if stage:
            earlier = table.copy()
            table = np.maximum.reduce([earlier,
                                       np.r_[96, earlier[:-1]],
                                       np.r_[earlier[1:], 0]])
            table[7+stage] = max(table[7+stage], 84)
        assert table[-1] == 0
        for h in range(length):
            parity = (phase + elapsed) % 2
            x = np.arange(-m+parity, m+1-parity, 2)
            # Three adjacent steps transported at speed one.
            marker = -700+phase+elapsed
            v = sum(a * (x <= marker+2*i) for i, a in enumerate([40, 31, 22]))
            selected = np.flatnonzero(np.diff(v))
            assert len(selected) == 3
            # Independent set propagation of the accelerated auxiliary fan.
            if not high_fan:
                high_fan = {phase}
            else:
                high_fan = {a+b for a in high_fan for b in (-1, 1)}
            if h == 0:
                assert len(high_fan) == (max(high_fan)-min(high_fan))//2+1
                start = max(high_fan)
                high_fan.update(start+2*(length+1)*i for i in range(1, k+1))
            fan = 60*np.isin(x, list(high_fan))
            edges = np.flatnonzero(np.diff(fan))[1:]
            assert len(edges) == 2*k+1
            v += fan
            selected = np.r_[selected, edges]
            # A second packet, this time read off a fixed coarser fast table.
            left = 800
            fast = 96*((x >= 620-elapsed) & (x < left))
            for l, (a, b) in enumerate(zip(table, table[1:])):
                lo = left + 33*l
                inside = (x >= lo) & (x < lo+33)
                if a > b:
                    fast[inside] = np.where(x[inside]-lo <= 6+h, a, b)
                else:
                    fast[inside] = np.where(lo+33-x[inside] <= 6+h, b, a)
            v += fast
            indices = np.flatnonzero(np.diff(fast))[1:]
            assert list(np.diff(fast)[indices]) == [z for z in np.diff(table) if z]
            selected = np.r_[selected, indices]
            sizes = np.diff(v)[selected]**2
            assert sum(sizes) > 13201
            if rank is None:
                rank = sizes.tolist()
            assert rank == sizes.tolist()
            sub = np.zeros(len(v))
            sub[selected+1] = sizes
            dx = -width*np.cumsum(sub)/sum(rank)
            if reflected:
                dx = -width-dx[::-1]
                v = v[::-1]
            assert abs(dx[0]) < 1.e-18 and abs(dx[-1]+width) < 1.e-18
            dy = v*(g/100)+2*stage*width
            assert np.min((1+np.diff(dx))**2+np.diff(dy)**2) >= 1-1.e-15
            if prev is not None:
                px, pv, pu, py = prev
                for step in (-1, 1):
                    # Look up neighbours by half-indices independently of parity.
                    targets = x + step
                    valid = (targets >= px[0]) & (targets <= px[-1])
                    ind = (targets[valid]-px[0])//2
                    assert np.all(px[ind] == targets[valid])
                    dv = v[valid]-pv[ind]
                    du = dx[valid]-pu[ind]
                    assert np.min(dv) >= 0
                    if h > 0:
                        assert np.all(dv[np.abs(du) > 1.e-18] > 0)
                    d2 = (du-step*.5)**2+(alpha+dy[valid]-py[ind])**2
                    assert np.min(d2) >= 1-1.e-15
                    tested += len(dv)
            prev = x, v, dx, dy
            elapsed += 1
    assert max(high_fan) == phase+elapsed-1+2*sum(
        (r+1)*k for r, k in zip(lengths, fan_count))
    return tested


if __name__ == '__main__':
    print("suffix profiles", suffix_test())
    print("slants", sum(geometry(i, side) for i in [0, 1] for side in [True, False]))
