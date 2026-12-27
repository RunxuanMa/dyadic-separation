"""Exact signed phase witnesses for one fewer point. No floating decisions."""

import math
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering


@total_ordering
@dataclass(frozen=True, eq=False)
class Q:
    a: F = F(0)
    b: F = F(0)

    def __add__(self, v):
        y = field(v)
        return Q(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, v):
        return self + (-field(v))

    def __rsub__(self, v):
        return field(v) - self

    def __mul__(self, v):
        y = field(v)
        return Q(self.a*y.a + 3*self.b*y.b, self.a*y.b + self.b*y.a)

    __rmul__ = __mul__

    def __truediv__(self, v):
        y = field(v)
        return self * Q(y.a, -y.b) * (F(1) / (y.a*y.a - 3*y.b*y.b))

    def __rtruediv__(self, v):
        return field(v) / self

    def __eq__(self, v):
        y = field(v)
        return self.a == y.a and self.b == y.b

    def __hash__(self):
        return hash(self.a) if not self.b else hash((self.a, self.b))

    def __lt__(self, v):
        y = self - v
        if y.b < 0:
            return y.a < 0 or y.a*y.a < 3*y.b*y.b
        return y.a < 0 and y.a*y.a > 3*y.b*y.b

    def decimal(self):
        # Display only
        return float(self.a) + float(self.b) * 3**0.5


def field(v):
    if isinstance(v, Q):
        return v
    assert isinstance(v, (str, int, F))
    return Q(F(v))


def mod1(x):
    while x < 0:
        x += 1
    while x >= 1:
        x -= 1
    return x


s = Q(F(0), F(1))


def check(D, z, reps, mass, margin, mu_floor):
    atoms = {}
    for t, total in reps:
        t = field(t)
        pair = {mod1(t), mod1(-t)}
        value = field(total)/len(pair)
        for x in pair:
            assert x not in atoms
            atoms[x] = value
    r = sum(atoms.values())
    assert r == field(mass)
    events = sorted([*atoms, *[mod1(t-z) for t in atoms]])
    gaps = [b-a for a, b in zip(events, events[1:] + [events[0]+1])]
    assert min(gaps) > field(".0004")
    vmin = field(100)
    var = mean = field(0)
    for a, gap in zip(events, gaps):
        t = mod1(a+gap/2)
        d = sum(y for x, y in atoms.items() if mod1(x-t) < z) - r*z
        vmin = min(vmin, d+1)
        var += gap*d*d
        mean += gap*d
    assert mean == 0 and vmin > field(margin)
    # Independent overlap formula for the variance
    overlap = field(0)
    for x, u in atoms.items():
        for y, v in atoms.items():
            h = mod1(x-y)
            overlap += u*v*(max(z-h, field(0)) + max(z+h-1, field(0)))
    assert overlap - (r*z)*(r*z) == var
    mu = D/(4*s)*var-r
    assert mu > field(mu_floor)
    print(D, "mass", r.decimal(), "margin", vmin.decimal(),
          "H", var.decimal(), "mu", mu.decimal(), "event gap", min(gaps).decimal())
    return mu, r


if __name__ == "__main__":
    z = (16+s)/23
    mu, r = check(23, z, [(0, "3.1"), (".146", "6.2"), (".382", "6.2"),
                         ((1-z)/4, "-6.2")], "9.3", ".03", "1.57")
    r2 = 2/(2*z-1)
    mu2 = 23/(4*s)*(r2/2-1)-r2
    assert mu2 < 0 < mu
    assert 23*s/128 * field(".31")*(r-r2) > field(".54")

    z = (17+s)/26
    mu, r = check(26, z, [(0, "4.9"), (".28", "9.8"), (".439", "9.8"),
                         (".468", ".70"), ((3-2*z)/4, "-11.2")],
                  14, ".013", "1.40")
    A = 1+3*s
    m3 = 26/(4*s)*(A-1)-3*A
    assert m3 < field(".92") < mu
    # P*>.31 and Phi(0,0)>.60, P*<.40 imply Phi(0,0)/P*>1.5.
    assert 26*s/128 * field(".31")*(r-A/2) > field("1.18")


def check44():
    z = (5+s)/11
    phi = z/2
    a = z/4
    x = [(field(".01"), field(".8")), (field(".47"), field(".8")),
         (a, field("-4.6"))]
    y = [(field(".17"), field(".8")), (field(".23"), field(".8")),
         (field(".5")-a, field("-4.6"))]
    r = sum(u for t, u in x)
    assert r == sum(u for t, u in y) == -3

    def f(t, m):
        return sum(u*(1-mod1(t-a)-mod1(t+a))/2 for a, u in m)

    results = []
    for X, Y in [(x, y), (y, x)]:
        jumps = {}
        for l, data in enumerate((X, Y)):
            for a0, u in data:
                for t in [a0, -a0]:
                    site = mod1(t-l*phi)
                    assert site not in jumps
                    jumps[site] = (2*l-1)*u/2
        events = sorted(jumps)
        gaps = [b-a for a, b in zip(events, events[1:]+[events[0]+1])]
        assert min(gaps) > field(".006")
        mean = var = field(0)
        vmin = field(100)
        for pos, gap in zip(events, gaps):
            t = pos + gap/2
            d = f(t+phi, Y) - f(t, X)
            assert d == f(pos+phi, Y) - f(pos, X)
            assert d + jumps[mod1(pos+gap)] == f(pos+gap+phi, Y) - f(pos+gap, X)
            mean += d*gap
            var += d*d*gap
            vmin = min(vmin, d+1)
        assert mean == 0 and vmin > field(".018")
        results.append((vmin, var))
    assert results[0] == results[1]
    mu = 44/(8*s)*var-r
    A = 2+4*s
    assert 44/(8*s)*(A-1)-2*A < field("7.32")
    assert mu > field("7.87")
    # H/(4 alpha) = log(1+sqrt(2))/sqrt(3) < .51.
    assert sum(F(882, 1000)**k/F(math.factorial(k)) for k in range(9)) > F(24143, 10000)
    assert F(14143, 10000)**2 > 2
    assert field(".882")/s < field(".51")
    # Use Phi_0 > .60, P_* < .40. The signed mass is negative.
    assert 44*s/128*(2*A*field(".20")-6*field(".40")) - field(".51") > field(".18")
    print(44, "mass per circle", r.decimal(), "margin", vmin.decimal(),
          "H", var.decimal(), "mu", mu.decimal())


if __name__ == "__main__":
    check44()
