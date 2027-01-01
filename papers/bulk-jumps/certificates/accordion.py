"""Independent coordinate checks for Accordion and AccordionSwap.

The stress solve is numerical. The pulse margins are checked with integers
and fractions. The physical separation tests also use the data before and
after the replacement, including two extra cells at either end.
"""
from fractions import Fraction as Q
from itertools import product
from math import sqrt
from random import Random

import numpy as np
from scipy.spatial import cKDTree

alpha = sqrt(3)/2
rng = Random(572012)


def sites(w, cuts, parity, b, extra=0):
    a = sqrt(1-b*b)
    H = 2*alpha*a
    points = {}
    for j in range(len(cuts)+1):
        for i in range(-extra, w+extra+1):
            p = parity*(-1)**i
            points["L", j, i] = (i*a, j*(H+b)+b*(1+p)/2)
            if i < w+extra and j < len(cuts):
                e = 1 if i >= cuts[j] else -1
                points["S", j, i] = ((i+.5)*a+alpha*b*e,
                                       j*(H+b)+alpha*a+b*(1-p*e/2))
    return points


def contacts(points):
    xy = np.array(list(points.values()))
    pairs = cKDTree(xy).query_pairs(1.3, output_type="ndarray")
    d2 = ((xy[pairs[:, 0]]-xy[pairs[:, 1]])**2).sum(axis=1)
    assert d2.min() > 1-2e-11
    return pairs[d2 < 1+2e-11], d2.min()


def stress(w, cuts, parity):
    L = len(cuts)
    b = .009/w**2
    a = sqrt(1-b*b)
    points = sites(w, cuts, parity, b)
    box = (w*a, L*(2*alpha*a+b)+b)
    xy = np.array(list(points.values()))
    pairs, _ = contacts(points)
    keys = list(points)
    rows = []
    n = len(keys)
    count_s = 0
    for x, y in pairs:
        if keys[x][0] == keys[y][0] == "S":
            count_s += 1
            continue
        r = np.zeros((n, 2))
        r[x] = xy[x]-xy[y]
        r[y] = -r[x]
        rows.append(r.ravel())
    assert count_s == L*(w-1)-sum(0 < u < w for u in cuts)
    for i in range(n):
        for k in range(2):
            assert -1e-12 <= xy[i, k] <= box[k]+1e-12
            for boundary, sign in [(0, 1), (box[k], -1)]:
                if abs(xy[i, k]-boundary) < 1e-12:
                    r = np.zeros((n, 2))
                    r[i, k] = sign
                    rows.append(r.ravel())
    mat = np.array(rows)
    assert mat.shape == (2*n+1, 2*n)
    left, singular, _ = np.linalg.svd(mat, full_matrices=True)
    z = left[:, -1]
    if z[0] < 0:
        z *= -1
    assert singular[-1] > 1e-9 and min(z) > 1e-11
    assert np.linalg.norm(z @ mat, ord=np.inf) < 1e-12

    # Read the vertical throughput directly from the incident forces.
    W = {}
    Ax, B, C, D = a/2+alpha*b, alpha*a-b/2, a/2-alpha*b, alpha*a+b/2
    gamma = 2*a*b/alpha
    for j in range(L):
        for i in range(w):
            k = keys.index(("S", j, i))
            tripod = mat[:, 2*k:2*k+2]
            ids, = np.nonzero(np.linalg.norm(tripod, axis=1) > .9)
            assert len(ids) == 3
            load = z[ids]
            vert = tripod[ids, 1]*load
            W[j, i] = value = sum(vert[vert > 0])
            expected = sorted([(1-gamma)/B, gamma/D, 1/D])
            assert np.max(np.abs(np.sort(load/value)-expected)) < 2e-8
            assert abs(Ax*(1-gamma)/B-C*(1+gamma)/D) < 1e-14
            # Test the two long endpoints' forces from this tripod
            # without inserting formula (2) in the stress solution.
            p = parity*(-1)**i
            s = (1-p*(1 if i >= cuts[j] else -1))//2
            for level in (j, j+1):
                for col in (i, i+1):
                    peak = (col == i) == (p == 1)
                    u = keys.index(("L", level, col))
                    force = load @ mat[ids, 2*u:2*u+2]/value
                    T = gamma*((1-s) if level == j else s)
                    a0 = int(level == j)
                    if peak:
                        test = [-p*C/D*(a0+T), T-a0]
                    else:
                        test = [p*C/D*(1-a0+T), 1-a0-T]
                    assert np.linalg.norm(force-test) < 4e-8
    data = np.array(list(W.values())).reshape(L, w)
    assert np.ptp(data.mean(axis=1)) < 1e-10
    assert abs(data-data.mean()).max() < 12*w*w*b*data.max()


def replace(w, cuts, b):
    q = w//7-1
    assert w % 14 == 0 and w >= 700
    assert Q(w, 4*q) < Q(1768, 1000) < Q(19, 10)**2/2
    assert Q(515, 100)+Q(19, 7)+Q(24, w) < Q(791, 100)
    before = sites(w, cuts, 1, b, extra=2)
    after = before.copy()
    contacts(before)
    peaks = set(range(7, w, 7))
    h = {(j, i): (j+int(i % 2 == 0))*100
         for j in (0, 3) for i in range(w+1)}
    for j in (1, 2):
        for i in range(w+1):
            high = any(c in peaks for c in range(i-j+1, i+j))
            h[j, i] = 100+2*j+max(0, (j-min(i, w-i))*98, 190*int(high))
        jumps = [i for i in range(w) if abs(h[j, i]-h[j, i+1]) == 190]
        assert len(jumps) == 2*q
        shift = (w-before["L", j, w][0])/(2*q)
        used = 0
        for i in range(1, w):
            used += int(i-1 in jumps)
            after["L", j, i] = (i-used*shift, 2*alpha*j+b*h[j, i]/100)
    short = 0
    for j, i in product(range(3), range(w)):
        if j == 2 and i in (0, w-1):
            short += 350
            continue
        k = max(h[j, i], h[j, i+1])+1
        assert min(h[j+1, i], h[j+1, i+1])-k >= 1
        short += k
        after["S", j, i] = (i+.5, (2*j+1)*alpha+b*k/100)
    assert short+sum(h[j, i] for j in (1, 2) for i in range(w+1)) < 791*w
    contacts(after)
    diff = (np.array(list(after.values()))-np.array(list(before.values())))/b
    # Worst horizontal choice under |F| <= c/8.
    assert (-diff[:, 1].sum()-abs(diff[:, 0]).sum()/8) > .25*w


def main():
    count = 0
    for w in (2, 3, 4):
        for parity, c0, c1 in product((-1, 1), range(w+1), range(w+1)):
            stress(w, [c0, c1], parity)
            count += 1
    for w in (5, 6, 9):
        for L in (1, 3, 5):
            stress(w, [rng.randrange(w+1) for _ in range(L)], rng.choice([-1, 1]))
            count += 1
    print(count, "finite rectangles, contact matrices and stresses checked")
    for w, b in product((700, 980, 2100), (1e-5, 4e-6)):
        for cuts in ([2, w-2, w//2], [w-1, 1, 3],
                     [rng.randrange(1, w) for _ in range(3)]):
            replace(w, cuts, b)
    print("18 four-row replacements checked")


if __name__ == "__main__":
    main()
