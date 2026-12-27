"""Rigorous midpoint bounds for the diagonal arc in CornerPressure.md."""
from math import isqrt

assert __debug__
S, N, H = 10**14, 10000, 128
s = isqrt(3*S*S)
assert S % (2*H) == S % (2*N) == 0


def partial(x, y):
    # Integral from y-1 to y at H midpoints. Reflect the points for convenience.
    a, b = x*x, (S-x)**2
    t = 0
    for v in range(S//(2*H), S, S//H):
        r = (v-y)**2
        t += isqrt(a+r)-isqrt(b+r)
    return t//H


sums = [0]
for j in range(5*N//2):
    v = (2*j+1)*(S//(2*N))
    x, y = (v*S//s) % S, v % S
    assert min(x, S-x) > 100
    d = -(4*S*(partial(x, y)+partial(y, x)*S//s))//s
    assert abs(d) < 3*S
    sums.append(sums[-1]+d)

# The constant at the origin is enclosed by corner_constant.py.
# Midpoint and rounding error < .0012 up to t=2.5.
assert 25000*(2*S//N+S//(H*H)+1000)+5*S < (12*S//10000)*N


def lower(i):
    return sums[i]-(65721+120)*S*N//100000


def upper(i, j):
    return max(sums[i:j+1])-(65690-120-30)*S*N//100000


assert 1000*lower(6800) > 301*S*N
assert 1000*lower(25000) > 333*S*N
assert 1000*upper(0, 5500) < 270*S*N
assert 1000*upper(0, 23500) < 305*S*N
assert 1000*upper(8000, 23500) < 290*S*N
print("Lower at .68, 2.50:", lower(6800)/(S*N), lower(25000)/(S*N))
print("Upper to .55, to 2.35, on [.80,2.35]:",
      upper(0, 5500)/(S*N), upper(0, 23500)/(S*N),
      upper(8000, 23500)/(S*N))
