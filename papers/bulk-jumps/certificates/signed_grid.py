"""Integer replay of (7) and actual finite distances. No score claims.

All coordinates are in a square of side M*k. Physical unit separation in
the note thus becomes sqrt(M*M+k*k). Positive phases use the nearest
index to the specified phase for this test, without optimizing the score.
"""
from math import gcd, isqrt


def build(x, y, j, level100):
    D = 3*y*y - x*x
    M, k = x, y
    for _ in range(j):
        M, k = 2*M+3*k, M+2*k
    g = gcd(M, k)
    m, h = M//g, k//g
    L = pow(h, -1, m)
    R = (1-L*h)//m
    T = 2*L*h-1
    N = 2*M*k//g

    def index(i, l):
        return ((i-l)//2 % g, (L*h*i+R*m*l) % N)

    def refl(a, b):
        return ((b-T*a) % g, (T*b+(1-T*T)*a) % N)

    # The q choices in Section 2
    if D == 44:
        qi, ql = (m+1, h) if h % 2 else (m, h+1)
    else:
        qi, ql = min(((i, l) for i in range(M//2, M//2+2)
                      for l in range(k//2, k//2+2) if not (i+l) % 2),
                     key=lambda p: (2*p[0]-M)**2 + 3*(2*p[1]-k)**2)
    assert 0 < qi < M and 0 < ql < k and (qi+ql) % 2 == 0
    holes = {index(i, l) for i in [qi, -qi] for l in [ql, -ql]}
    assert len(holes) == 4
    assert all(refl(a, b) in holes for a, b in holes)
    weights = [[0]*N for _ in range(g)]

    # A pair specified by total mass in hundredths is split in half.
    # The array uses units 1/200, including at a fixed phase.
    def pair(a, b, amount):
        weights[a][b % N] += amount
        weights[(-a) % g][(-b-1) % N] += amount

    def place(a, center, amount):
        # center in thousandths, rounded to the closest edge midpoint
        pair(a, (center*N)//1000, amount)

    if D == 11:
        # A rational perturbation in the direction of Eleven (4).
        for a, b in holes:
            if 2*b < N:
                pair(a, b, -877)
        for center in [145, 250, 355]:
            place(0, center, 873)
    elif D == 23:
        a, b = min(holes, key=lambda ab: ab[1])
        assert 50*N < 1000*b < 60*N
        pair(a, b, -620)
        for center in [0, 146, 382]:
            place(0, center, 310 if center == 0 else 620)
    elif D == 26:
        a, b = min(holes, key=lambda ab: min(abs(1000*ab[1]-390*N),
                                             abs(1000*ab[1]-110*N)))
        offset = 0 if 1000*b > 350*N else 500
        assert abs(1000*b - (390 if not offset else 110)*N) < 3*N
        pair(a, b, -1120)
        for center, amount in [(0, 490), (280, 980), (439, 980), (468, 70)]:
            place(0, offset+center, amount)
    else:
        assert D == 44
        a, b = min(holes, key=lambda ab: ab[1])
        l, c = min((ab for ab in holes if ab[0] != a), key=lambda ab: ab[1])
        assert abs(1000*b-153*N) < 3*N and abs(1000*c-347*N) < 3*N
        pair(a, b, -460)
        pair(l, c, -460)
        for center in [10, 470]:
            place(a, center, 80)
        for center in [170, 230]:
            place(l, center, 80)

    # Each reflected
    # pair uses its total mass in hundredths.
    r200 = sum(weights[0])
    assert r200 == {11: 1730, 23: 1860, 26: 2800, 44: -600}[D]
    assert all(sum(w) == r200 for w in weights)
    H0 = 200*N
    q = []
    for w in weights:
        layer = [0]
        for value in w:
            layer.append(layer[-1]+value*N-r200)
        assert layer.pop() == 0
        assert all(layer[b] == -layer[-b] for b in range(N))
        q.append(layer)

    scale = 10**12
    d = M*M+k*k
    W = k*(2*k*scale-isqrt(d*scale*scale)-1)
    assert W > 0
    # W/scale <= B*d <= (W+k)/scale
    den = 8*k*k*M*M*N*H0**2 * scale
    Z = den//H0
    p = []
    for a in range(g):
        sq = []
        for b in range(N):
            i, l = refl(a, b)
            sq.append((q[(i+1) % g][(l+T) % N]-q[i][l])**2)
        energy = sum(sq)
        diff = 0
        layer = []
        for b in range(N):
            layer.append(Z*q[a][b]+W*d*diff)
            diff += energy-N*sq[b]
        assert diff == 0
        assert all(layer[b] == -layer[-b] for b in range(N))
        p.append(layer)

    # Point coordinates are integers after multiplication by den0.
    den0 = 2*M*k*scale*den
    limit = M*k*den0
    minimum = None
    edges = count = 0
    sites = {}
    for i in range(M+1):
        for l in range(i % 2, k+1, 2):
            if (i, l) == (qi, ql):
                continue
            a, b = index(i, l)
            x0, y0 = refl(a, b)
            dx = M*W*(p[a][b]+p[x0][y0])
            dy = k*W*(p[a][b]-p[x0][y0])
            assert 10000*(dx*dx+dy*dy) < d*den0*den0
            u, v = i*k*den0+dx, l*M*den0+dy
            assert 0 <= u <= limit and 0 <= v <= limit
            sites[i, l] = (u, v)
            count += 1
            for u0, v0 in [(i-1, l-1), (i-1, l+1), (i-2, l)]:
                if (u0, v0) in sites:
                    j0, k0 = sites[u0, v0]
                    dist = (j0-u)**2+(k0-v)**2
                    if minimum is None or dist < minimum:
                        minimum = dist
                    edges += 1
    assert count == ((M+1)*(k+1)+1)//2-1
    # Non-neighbors have original distance at least 1.4 sqrt(d).
    assert min(2*M, 3*k)*5 > 7*(isqrt(d)+1)
    num = 100*d*N*scale + level100*(W+k if level100 >= 0 else W)
    mul = 100*d*N*scale
    assert 100*num < 102*mul
    assert minimum*mul**2 > d*den0**2*num**2
    print("D", D, "j", j, "points", count, "short pairs", edges,
          "mu >", level100, "/100")


if __name__ == "__main__":
    build(1, 2, 4, -342)
    build(-2, 3, 4, 50)
    build(1, 3, 4, 100)
    build(2, 4, 4, 740)
