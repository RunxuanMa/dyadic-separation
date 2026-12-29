"""Exact checks for J120-lock-zh.md. Python 3.9+, no dependencies.
Floats are only used to propose the two arrays B and w.
"""
from math import isqrt
from itertools import combinations, combinations_with_replacement

T = 10**22
LO, HI = 971648372034, 971648372035
DEN = 10**11
assert T % DEN == 0


class I:
    """Closed interval with endpoints in T^(-1) Z."""
    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    @staticmethod
    def exact(x):
        if isinstance(x, I):
            return x
        assert type(x) is int
        return I(x*T, x*T)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        b = I.exact(other)
        return I(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        b = I.exact(other)
        z = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I(min(z)//T, -(-max(z)//T))

    __rmul__ = __mul__

    def inv(self):
        assert self.lo > 0
        return I(T*T//self.hi, -(-T*T//self.lo))

    def root(self):
        assert self.lo >= 0
        return I(isqrt(self.lo*T), isqrt(self.hi*T)+1)


def geometry(l, u):
    L = I(l*(T//DEN), u*(T//DEN))
    h = I.exact(3).root()*I.exact(2).inv()
    half = I.exact(2).inv()
    d = L-2-8*h
    b = (1-d*d).root()
    a = (L-9-b)*half
    c = (1-(half+a)*(half+a)).root()
    px, py = I.exact(2), 1+4*h
    vx, vy = 3+a-px, 3*h+c-py
    r = ((vx*vx+vy*vy).inv()-half*half).root()
    x, y = px+vx*half-vy*r, py+vy*half+vx*r
    dx, dy = x-(L-6-half-a), y-(L-4*h-c)
    return dx*dx+dy*dy-1, (I.exact(1), h, L, b, c, x, y)


class Form(tuple):
    """An affine form, coefficients in units of 1/4."""
    def __add__(self, other):
        return Form(x+y for x, y in zip(self, other))

    def __neg__(self):
        return Form(-x for x in self)

    def __sub__(self, other):
        return self+(-other)

    def __rmul__(self, m):
        return Form(m*x for x in self)

    def value(self, values):
        return sum(x*y for x, y in zip(self, values))*I.exact(4).inv()


def quad(x, y):
    """Coefficients of 16(x^2+y^2-1) in monomials U_i U_j, i<=j."""
    return tuple((1+(i != j))*(x[i]*x[j]+y[i]*y[j])-16*(i == j == 0)
                 for i, j in combinations_with_replacement(range(7), 2))


def template():
    e, fh, fL, fb, fc, fx, fy = [Form(int(i == j) for i in range(7)) for j in range(7)]
    one, half = 4*e, 2*e
    h, L, b, c, x, y = [4*w for w in (fh, fL, fb, fc, fx, fy)]
    d = L-2*one-8*h
    a = 2*fL-18*e-2*fb
    laws = [
        quad(one, 0*e), quad(half, h), quad(b, d), quad(half+a, c),
        quad(x-2*one, y-one-4*h), quad(x-3*one-a, y-3*h-c),
        quad(x-L+13*half+a, y-L+4*h+c)
    ]
    pts = []
    for j in range(5):
        k = (j+1)//2
        for i in range(10):
            x0 = i*one + (j % 2)*half
            if i < 5-k:
                p = (x0, j*h)
            elif i < 5-k+j:
                p = (x0+a, (j-1)*h+c)
            elif i < 10-k:
                p = (x0+2*a, j*h)
            else:
                p = (x0+L-19*half, (j-1)*h+d)
            pts.append(p)
    pts += [(i*one, 4*h+one) for i in range(3)]
    pts += [(x+i*one, y) for i in range(2)]
    pts += [(i*one+half+a, 4*h+c) for i in (5, 6)]
    pts += [(i*one+L-9*one, 4*h+d) for i in (7, 8, 9)]
    assert len(pts) == 60
    pts += [(L-u, L-v) for u, v in pts]
    return pts, L, laws


def matrix():
    fl = geometry(LO, LO)[0]*(10**13)
    fr = geometry(HI, HI)[0]*(10**13)
    assert -269*T < fl.lo <= fl.hi < -268*T
    assert 233*T < fr.lo <= fr.hi < 234*T
    _, values = geometry(LO, HI)
    pts, L, laws = template()
    A = []
    hits = [0]*len(laws)
    for i, p in enumerate(pts):
        for j, x in enumerate(p):
            for gap, sign in ((x, 1), (L-x, -1)):
                if any(gap):
                    assert gap.value(values).lo > 0
                else:
                    A.append({2*i+j: I.exact(sign)})
    assert len(A) == 34
    s = I.exact(0)
    for i, j in combinations(range(120), 2):
        u, v = (x-y for x, y in zip(pts[i], pts[j]))
        dx, dy = u.value(values), v.value(values)
        distance = (dx*dx+dy*dy).root()
        s += distance
        if distance.lo > T:
            continue
        q = quad(u, v)
        assert q in laws, (i, j, q, distance.lo, distance.hi)
        hits[laws.index(q)] += 1
        A.append({2*i: dx, 2*i+1: dy, 2*j: -dx, 2*j+1: -dy})
    s *= values[2].inv()
    print("pairs by identity", hits, "constraints", len(A), "score times", T, s.lo, s.hi)
    assert len(A) == 302
    assert 406214*T < 100*s.lo <= 100*s.hi < 406215*T
    return A


D = 10**9
N = 240


def propose(A):
    rows = [{i: (v.lo+v.hi)/(2*T) for i, v in a.items()} for a in A]
    aug = [[0.]*N+[float(i == j) for j in range(N)] for i in range(N)]
    for a in rows:
        for i, x in a.items():
            for j, y in a.items():
                aug[i][j] += x*y
    for i in range(N):
        pivot = aug[i][i]
        t = aug[i] = [x/pivot for x in aug[i]]
        for j, r in enumerate(aug):
            if i != j and r[i]:
                c = r[i]
                aug[j] = [x-c*y for x, y in zip(r, t)]
    B = [[sum(x*aug[i][j] for i, x in a.items()) for j in range(N, 2*N)]
         for a in rows]
    w = [1.]*len(A)
    for _ in range(300):
        u = [max(x, 1.) for x in w]
        g = [0.]*N
        for a, x in zip(rows, u):
            for j, y in a.items():
                g[j] += x*y
        w = [x-sum(y*z for y, z in zip(b, g)) for x, b in zip(u, B)]
    return [[round(x*D) for x in b] for b in B], [round(x*D) for x in w]


def verify(A, B, w):
    assert len(w) == len(B) == len(A) == 302
    assert all(len(b) == N and all(type(x) is int for x in b) for b in B)
    assert all(type(x) is int for x in w)
    assert D < 4*min(w) and max(w) < 15*D
    bn = [sum(map(abs, b)) for b in B]
    assert max(bn) <= 30*D
    # A = (m +/- r)/T. Errors are bounded before taking max row sum.
    err = [[-int(i == j)*T*D for j in range(N)] for i in range(N)]
    err_rad = [0]*N
    residual = [0]*N
    res_rad = [0]*N
    for a, b, n, weight in zip(A, B, bn, w):
        for i, v in a.items():
            assert 0 <= i < N
            m = (v.lo+v.hi)//2
            r = max(v.hi-m, m-v.lo)
            err[i] = [x+m*y for x, y in zip(err[i], b)]
            err_rad[i] += r*n
            residual[i] += m*weight
            res_rad[i] += r*abs(weight)
    re = max(sum(map(abs, x))+r for x, r in zip(err, err_rad))
    rw = max(abs(x)+r for x, r in zip(residual, res_rad))
    assert 4*re <= T*D and 10000*rw <= T*D
    print("max B row, w range times", D, max(bn), min(w), max(w))
    print("two errors times", T*D, re, rw)


def trial(coords, den, num, score):
    words = list(map(int, coords.split()))
    assert len(words) == 240 and 0 <= min(words) <= max(words) <= den
    pts = list(zip(words[::2], words[1::2]))
    sq = [(x-u)**2+(y-v)**2 for (x, y), (u, v) in combinations(pts, 2)]
    assert min(sq)*num**2 > (den*10000)**2
    s = sum(isqrt(z*10**16) for z in sq)
    assert s > score*den*10**5
    print("denominator", den, "min squared numerator", min(sq), "floor score x1000", s//(den*10**5))


def main():
    if not __debug__:
        raise RuntimeError("checks require assertions")
    A = matrix()
    verify(A, *propose(A))
    trial(T1, 9716000, 97161, 4086002)
    trial(T2, 9744000, 97441, 4096824)
    print("all checks passed")


T1 = """
0 0  1000000 0  2000000 0  3000000 0  4000000 0
5000000 0  6000000 0  7000000 0  8000000 0  9716000 0
8858000 513650  500000 866025  1500000 866025  2500000 866025  3500000 866025
4500000 866025  5500000 866025  6500000 866025  7984166 999875  9716000 1027299
8842166 1513524  7035496 1710563  0 1732051  1000000 1732051  2000000 1732051
3000000 1732051  4000000 1732051  5000000 1732051  6000000 1732051  7984093 2027051
9716000 2027299  8849975 2527299  6535496 2576589  500000 2598076  1500000 2598076
2500000 2598076  3500000 2598076  4500000 2598076  5500000 2598076  7983949 3027299
9716000 3027299  7066093 3424213  6035496 3442614  0 3464102  1000000 3464102
2000000 3464102  3000000 3464102  4000000 3464102  5000000 3464102  8849975 3527299
7983949 4027299  9716000 4027299  276945 4424987  1276945 4424987  2276945 4424987
3276945 4424987  4276945 4424987  7068497 4429726  5939576 4438003  8849975 4527299
7983949 5027299  9716000 5027299  0 5385873  1000000 5385873  2000000 5385873
3000000 5385873  4000000 5385873  6068497 5429658  7068497 5429726  8849975 5527299
7983949 6027299  9716000 6027299  500000 6251898  1500000 6251898  2500000 6251898
3500000 6251898  4500000 6251898  5572208 6297816  6577261 6300752  8849975 6527299
9716000 7027299  0 7117924  1000000 7117924  2000000 7117924  3000000 7117924
4000000 7117924  5000000 7117924  7084927 7162306  6072208 7163841  8084888 7171226
500000 7983949  1500000 7983949  2500000 7983949  3500000 7983949  4500000 7983949
5500000 7983949  8716875 7985465  9716000 8027299  6572208 8029866  7577182 8032757
8181084 8829816  0 8849975  1000000 8849975  2000000 8849975  3000000 8849975
4000000 8849975  5000000 8849975  6000000 8849975  9180208 8871650  7072208 8895892
500000 9716000  1500000 9716000  2500000 9716000  3500000 9716000  4500000 9716000
5500000 9716000  6500000 9716000  7644417 9716000  8644417 9716000  9716000 9716000
"""

T2 = """
0 0  1000000 0  2000000 0  3000000 0  4000000 0
5000000 0  6000000 0  7011949 0  8011949 0  9744000 0
8877975 500000  6505975 862548  500000 866025  1500000 866025  2500000 866025
3500000 866025  4500000 866025  5500000 866025  8011949 1000000  9744000 1000000
8877975 1500000  7059468 1695402  6005975 1728574  0 1732051  1000000 1732051
2000000 1732051  3000000 1732051  4000000 1732051  5000000 1732051  8011949 2000000
9744000 2000000  8877975 2500000  6601376 2584306  5505975 2594599  500000 2598076
1500000 2598076  2500000 2598076  3500000 2598076  4500000 2598076  8011949 3000000
9744000 3000000  7115071 3442279  6088280 3442638  5005975 3460625  0 3464102
1000000 3464102  2000000 3464102  3000000 3464102  4000000 3464102  8877975 3500000
8011949 4000000  9744000 4000000  3299152 4418307  4299152 4418307  6115071 4442279
7115071 4442279  0 4464102  1000000 4464102  2000000 4464102  8877975 4500000
8011949 5000000  9744000 5000000  2995670 5371144  3995670 5371144  6115071 5442279
7115071 5442279  0 5464102  1000000 5464102  2000000 5464102  8877975 5500000
9744000 6000000  8014977 6005209  2578339 6279898  3578339 6279898  4578339 6279898
500000 6330127  1500000 6330127  5661169 6333330  6661169 6333330  8881003 6505209
9744000 7011949  2078339 7145924  3078339 7145924  4078339 7145924  5078339 7145924
0 7196152  1000000 7196152  6161169 7199356  7161169 7199356  8161169 7199356
1578339 8011949  2578339 8011949  3578339 8011949  4578339 8011949  5578339 8011949
8744000 8011949  9744000 8011949  500000 8062178  6661169 8065381  7661169 8065381
1078339 8877975  2078339 8877975  3078339 8877975  4078339 8877975  5078339 8877975
6078339 8877975  8244000 8877975  9244000 8877975  0 8928203  7161169 8931406
578339 9744000  1578339 9744000  2578339 9744000  3578339 9744000  4578339 9744000
5578339 9744000  6578339 9744000  7744000 9744000  8744000 9744000  9744000 9744000
"""

if __name__ == "__main__":
    main()
