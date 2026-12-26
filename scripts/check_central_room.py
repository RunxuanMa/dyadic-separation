"""Certify the square cell in CentralRoom.md over Q(sqrt(3))."""
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations
from typing import NamedTuple


class Q(NamedTuple):
    a: F = F(0)
    b: F = F(0)

    def __add__(self, other):
        if not isinstance(other, Q):
            other = Q(F(other))
        return Q(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Q):
            return Q(self.a * other, self.b * other)
        return Q(self.a * other.a + 3 * self.b * other.b,
                 self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Q):
            return self * F(1, other)
        return self * Q(other.a, -other.b) / (other.a**2 - 3 * other.b**2)

    def positive(self):
        if self.b >= 0:
            return self.a > 0 or 3 * self.b**2 > self.a**2
        return self.a > 0 and self.a**2 > 3 * self.b**2


ZERO, ONE, R = Q(), Q(F(1)), Q(F(0), F(1))
H = 2 + R
D = 1 + R
W = 2 * H


def turn(p):
    x, y = p
    return W - y, x


def sub(p, q):
    return p[0] - q[0], p[1] - q[1]


def norm2(p):
    return p[0] * p[0] + p[1] * p[1]


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def cell():
    outer = [(ZERO, D), (D / 2, (3 + R) / 2), ((3 + R) / 2, D / 2),
             (D, ZERO), (H, ONE)]
    points = []
    for _ in range(4):
        points += outer
        outer = [turn(p) for p in outer]
    half = [(-D / 2, (R - 1) / 2), ((1 - R) / 2, D / 2), (ONE, ONE)]
    points += [(H + s * x, H + s * y) for s in (1, -1) for x, y in half]
    points.append((H, H))
    return points


def faces():
    # Every face is oriented counterclockwise.
    for i in range(0, 20, 5):
        j = (i + 5) % 20
        yield [i, 40 + i // 5, i + 3, i + 2, i + 1], 12
        yield [i + 3, j, i + 4], 4
        yield [i, i + 1, (i - 1) % 20], 3
        yield [i + 3, i + 4, i + 2], 3
    for i in range(6):
        p, q = 20 + i, 20 + (i + 1) % 6
        yield [[17, 19, 20], [16, 21, 14], [12, 22, 11],
               [9, 23, 7], [6, 24, 4], [2, 25, 1]][i], 3
        a, c = [(17, 16), (14, 12), (11, 9), (7, 6), (4, 2), (1, 19)][i]
        yield [a, p, q, c], 4
        yield [p, 26, q], 3


def rank(rows):
    pivots = {}
    for row in rows:
        row = row.copy()
        while row:
            k = min(row)
            if k not in pivots:
                pivots[k] = {j: a / row[k] for j, a in row.items()}
                break
            coeff = row[k]
            for j, a in pivots[k].items():
                v = row.get(j, ZERO) - coeff * a
                if v != ZERO:
                    row[j] = v
                else:
                    row.pop(j, None)
    return len(pivots)


def certify():
    points = cell()
    P = dict(enumerate(points))
    for i in range(4):
        P[40 + i] = [(ZERO, ZERO), (W, ZERO), (W, W), (ZERO, W)][i]
    # The unscaled squared distances must be divided by two.
    for c in range(4):
        for i, p in enumerate(points):
            d2 = norm2(sub(p, P[40+c]))
            if i in range(5*c, 5*c+4):
                assert d2 == D*D
            else:
                assert (d2 - 8).positive()
    assert (W*W/2 - 31*R/2*F(201, 200)**2).positive()
    assert set(map(lambda p: (W-p[0], W-p[1]), points)) == set(points)
    contacts = set()
    sides = [[0, 18], [3, 5], [8, 10], [13, 15]]
    for j, side in enumerate(sides):
        assert [i for i, p in enumerate(points)
                if p[j % 2] == (ZERO if j < 2 else W)] == side
    for p in points:
        for coord in p:
            for gap in (coord, W - coord):
                assert gap == ZERO or not (ONE - gap).positive()
    for i, j in combinations(range(27), 2):
        gap = norm2(sub(P[j], P[i])) - 2
        if gap == ZERO:
            contacts.add((i, j))
        else:
            assert gap.positive()
    assert len(contacts) == 52
    # Verify the face partition, then the force at every contact.
    weights = defaultdict(lambda: ZERO)
    counts, chain = Counter(), Counter()
    for face, degree in faces():
        counts[len(face), degree] += 1
        for i, j in zip(face, face[1:] + face[:1]):
            assert all(det(sub(P[j], P[i]), sub(P[h], P[i])).positive()
                       for h in face if h not in (i, j))
            if chain[j, i] > 0:
                chain[j, i] -= 1
            else:
                chain[i, j] += 1
            edge = tuple(sorted((i, j)))
            if 40 <= max(i, j) or (degree == 4 and len(face) == 3 and
                                   edge not in contacts):
                continue
            assert edge in contacts
            weights[edge] += {3: R / 6, 4: ONE / 2, 12: 1 + R / 2}[degree]
        if len(face) == degree == 4:
            assert norm2(sub(P[face[2]], P[face[0]])) == 4 * ONE
    boundary = [40, 3, 5, 41, 8, 10, 42, 13, 15, 43, 18, 0]
    assert +chain == Counter(zip(boundary, boundary[1:] + boundary[:1]))
    assert counts == {(5, 12): 4, (3, 4): 4, (4, 4): 6, (3, 3): 20}
    assert set(weights) == contacts
    force = [[ZERO, ZERO] for _ in P]
    rows = []
    for (i, j), w in weights.items():
        assert w.positive()
        row = {}
        for d, val in enumerate(sub(P[j], P[i])):
            force[i][d] += w * val
            force[j][d] -= w * val
            if val != ZERO:
                row[2*i+d] = -val
                row[2*j+d] = val
        rows.append(row)
    for side, ids in enumerate(sides):
        for i in ids:
            force[i][side % 2] -= (H if side < 2 else -H)
    assert all(x == ZERO and y == ZERO for x, y in force), force
    # Width from the mean horizontal velocity difference at the side pairs.
    width = {2*i: ONE/2 for i in sides[2]} | {2*i: -ONE/2 for i in sides[0]}
    def relation(i, j, d, sign):
        row = {a: -sign*H*b for a, b in width.items()}
        row[2*j+d], row[2*i+d] = ONE, -ONE
        return row
    extra = [relation(3, 5, 0, 1), relation(15, 13, 0, 1),
             relation(0, 18, 1, -1), relation(8, 10, 1, -1)]
    assert rank(rows) == rank(rows + extra) == 50
    assert rank(rows + [width]) == 51
    print("Cell: 27 sites, 52 contacts, 34 faces, positive equilibrium.")
    print("Ranks for contacts, side relations and fixed width: 50, 50, 51.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    certify()
