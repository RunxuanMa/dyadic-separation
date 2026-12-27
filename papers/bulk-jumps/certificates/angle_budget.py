"""Angle-weighted single vacancy inequality. Closed intervals, integers only."""
from itertools import product
from math import isqrt

from ring_sectors import check as sector

assert __debug__
S = 10**10
S2 = S*S
rt = isqrt(3*S2)
assert rt*rt < 3*S2 < (rt+1)**2


def times(z, w):
    x, y = z
    a, b = w
    return x*a-y*b, x*b+y*a


def chord(a, b, c):
    # Upper bound for S times the chord of the angle error at c.
    H = 4*a*a*b*b-(a*a+b*b-c*c)**2
    z = (a*a+b*b-c*c, isqrt(H))
    w = (S, rt)
    for t in (-a, -b, c, c):
        w = times(w, (isqrt(4*S2-t*t), t))
    q = 2*a*b
    m = (2*S)**5
    x = z[0]*m-w[0]*q
    y = z[1]*m-w[1]*q
    return (isqrt((x*x+y*y)*S2)+1)//(q*m)+6


def fmax(a, b):
    # Upper bound for 1000*S times H_0.
    return min(430*(b-S), 25*S+160*(b-S), 180*(rt+1-a))


def heron_min(lo, hi):
    # Heron's radicand is separately concave in each squared length.
    ends = [(a*a, b*b) for a,b in zip(lo,hi)]
    return min(4*i*j-(i+j-k)**2 for i,j,k in product(*ends))


def bisect(lo, hi):
    j = max(range(3), key=lambda i: hi[i]-lo[i])
    h = (lo[j]+hi[j])//2
    assert lo[j] < h < hi[j], (lo, hi)
    return (lo, hi[:j]+(h,)+hi[j+1:]), (lo[:j]+(h,)+lo[j+1:], hi)


def test(long):
    if long:
        todo = [((S, 3*S//2, rt), (rt+1, rt+1, 7*S//4), 0)]
    else:
        todo = [((S,S,S), (rt+1,)*3, 0)]
    count = [0]*5
    depth = 0
    while todo:
        lo, hi, d = todo.pop()
        depth = max(depth,d)
        count[0] += 1
        a,b,c = lo
        A,B,C = hi
        if a>B or b>C or a>C:
            count[1] += 1
            continue
        if not long and max(A,B)<=S+S//1000 and (
                C<=S+S//1000 or c>=rt+1-S//1000):
            count[2] += 1
            continue
        val = 250*(isqrt(3*heron_min(lo,hi))//S-3*S)
        val -= fmax(a,A)+fmax(b,B)+(17*S if long else fmax(c,C))
        if val > 0:
            t = ((a+A)//2, (b+B)//2, (c+C)//2)
            rad = A-t[0]+B-t[1]+C-t[2]
            # |angle error| <= 1.26 * chord at t + 2.5 * radius
            if val > 1650*rad+832*max(chord(*(t[i:]+t[:i])) for i in range(3)):
                count[3] += 1
                continue
        count[4] += 1
        for p,q in bisect(lo,hi):
            todo.append((p,q,d+1))
    print("long" if long else "ordinary", count, "depth", depth, flush=True)


def derivative(lo, hi, w):
    # a is long, b varies. Multiply the inequality by b times sqrt(H).
    a,b,c = lo
    A,B,C = hi
    hmax = 4*A*A*B*B-max(0,a*a+b*b-C*C,c*c-A*A-B*B)**2
    hl = isqrt(heron_min(lo,hi))
    hh = isqrt(hmax)+1
    tl = hl//(isqrt(4*S2-b*b)+1)
    th = hh//isqrt(4*S2-B*B)+1
    vals = [
        2*B*(b-th), 2*B*(B-tl),
        c*c-A*A-B*B+b*tl, C*C-a*a-b*b+B*th,
        a*a-B*B-C*C+b*tl, A*A-b*b-c*c+B*th,
    ]
    err = max(map(abs, vals))
    assert a*a+c*c > B*B
    return 500*rt*b*b*(a*a+c*c-B*B) > S2*(w*B*hh+660*err*S)


def prove(t, w):
    high = (1000+t)*S//1000
    todo = [((rt,S,S), (7*S//4,high,high), 0)]
    count = depth = 0
    while todo:
        lo,hi,d = todo.pop()
        depth = max(depth,d)
        count += 1
        if not derivative(lo,hi,w):
            for p,q in bisect(lo,hi):
                todo.append((p,q,d+1))
    print("derivative", t, w, count, "depth", depth, flush=True)


if __name__ == "__main__":
    # Only the two-point inequality is used. The new angular payments
    # replace the old test of a maximum length along the rays.
    case = (375, None, 350, 290, 240)
    for alt in (False, True):
        sector(case, alt)
    for bound, slope in [(45,690), (90,660), (500,225)]:
        prove(bound, slope)
    test(True)
    test(False)
