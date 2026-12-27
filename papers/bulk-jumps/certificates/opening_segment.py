"""A finite segment in OpeningBall, independently checked by integer distances.

Floats propose the two endpoints. Only the rounded integer coordinates enter
the proof of feasibility for every parameter along the segment. The square
has side M*k*scale. The sample is not claimed to optimize either endpoint.
"""
from math import sqrt, isqrt

assert __debug__
M, k = 1, 2
for _ in range(4):
    M, k = 2*M+3*k, M+2*k
N = 2*M*k
L = pow(k, -1, M)
Z = 2*k*L
T = Z-1
d = M*M+k*k
b = 11*k/(2*k+sqrt(d))    # B*d
scale = 10**14
side = M*k*scale


def index(i, j):
    return ((Z//2)*i+(1-Z//2)*j) % N


q = min(((i, j) for i in (M//2, M//2+1) for j in (k//2, k//2+1)
         if (i+j) % 2 == 0), key=lambda p: (2*p[0]-M)**2+3*(2*p[1]-k)**2)
holes = {index(x, y) for x in (q[0], -q[0]) for y in (q[1], -q[1])}


def primitive(weights):
    m = sum(weights)/N
    f = [0.0]
    for v in weights[:-1]:
        f.append(f[-1]+(v-m))
    # Enforce exact antisymmetry before rounding.
    return [(v-f[-i])/2 for i, v in enumerate(f)]


def weights(positive, negative):
    w = [0.0]*N
    for i in holes:
        if 2*i < N:
            w[i] = w[-1-i] = negative
    for phase in (145, 250, 355):
        i = phase*N//1000
        w[i] = w[-1-i] = positive
    return w


def move(f, i):
    x, y = f[i], f[T*i % N]
    return b*(x+y)/(2*k), b*(x-y)/(2*M)


def edge_delta(f, i):
    x, y = move(f, i)
    u, v = move(f, (i+1) % N)
    return u-x, v-y


# Original feasible sample.
w = weights(873/200, -877/200)
f = primitive(w)
theta = N*b*d/(8*k*k*M*M)
y = primitive([a-theta/N*(f[(T*(i+1)) % N]-f[(T*i) % N])**2
               for i, a in enumerate(w)])
# Signed target and its correction.
w = weights(0.0, -5/3)
f = primitive(w)
for i in range(N):
    e, h = edge_delta(y, i)
    u, v = edge_delta(f, i)
    w[i] += (e*e+h*h-2*(e*u+h*v))/(2*b)
target = primitive(w)


def point(i, j, phase):
    u, v = move(phase, index(i, j))
    return (i*k*scale+round(u*scale), j*M*scale+round(v*scale))


def sq(x, y):
    return (x[0]-y[0])**2+(x[1]-y[1])**2


def displ(x, y):
    return (y[0]-x[0], y[1]-x[1])


# Exact integer stage.
sites = {}
local = 0
start_min = corrected_min = 10*d*scale*scale
for i in range(M+1):
    for j in range(i % 2, k+1, 2):
        if (i, j) == q:
            continue
        r = (i*k*scale, j*M*scale)
        x0, x1 = point(i, j, y), point(i, j, target)
        for x in (x0, x1):
            assert all(0 <= c <= side for c in x)
            assert 10000*sq(x, r) < d*scale*scale
        sites[i, j] = x0, x1
        for p in ((i-1, j-1), (i-1, j+1), (i-2, j)):
            if p not in sites:
                continue
            y0, y1 = sites[p]
            start_min = min(start_min, sq(x0, y0))
            correction = sq(displ(x0, x1), displ(y0, y1))
            corrected_min = min(corrected_min, sq(x1, y1)-correction)
            local += 1

assert len(sites) == (M+1)*(k+1)//2-1
assert (5*min(2*M, 3*k))**2 > 49*d
# Distant pairs start at >= 1.4 sqrt(d)*scale in the undeformed grid.
# The displacement of each point stays below .01 sqrt(d)*scale.
S = 10**16
lower = k*(2*k*S-isqrt(d*S*S)-1)
assert lower > 0
for val, m100 in [(start_min, -342), (corrected_min, -325)]:
    den = 100*S*d*N
    num = den+m100*lower
    assert 0 < num < den and val*den**2 > d*(scale*num)**2
print("D=11, j=4,", len(sites), "sites,", local,
      "short pairs. Certified mu(u) >= -3.42 + .17*u for all u in [0,1].")
