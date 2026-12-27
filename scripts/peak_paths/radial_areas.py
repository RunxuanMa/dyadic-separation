"""Rational interval check of the radial weight inequality.

The three edge variables range continuously from one to sqrt(3).
The two equality corners have separate derivative estimates in the note.
"""
from math import isqrt
from itertools import product

assert __debug__
S = 10**10
s = isqrt(3*S*S)
assert s*s < 3*S*S < (s+1)**2


def fee(l, u):
    # Upper bound for H times 100000 S, t=length-1, x=sqrt(3)-length.
    t, T, x = l-S, u-S, s+1-l
    radial = min(14900*T-(10700*t*t*S+7100*t**3)//(S*S), 32500*x-400*S)
    side = min(12900*T, 980*S-(1150*t*S+190*t*t)//S, 2000*x-66*S)
    return max(0, radial, side)


def heron_min(lo, hi):
    return min(4*a*b-(a+b-c)**2 for a, b, c in product(
        *((x*x, y*y) for x, y in zip(lo, hi))))


def times(p, q):
    return p[0]*q[0]-p[1]*q[1], p[1]*q[0]+p[0]*q[1]


def chord(a, b, c):
    # exp(i theta_c) and its angular approximation.
    den = 2*a*b
    w = a*a+b*b-c*c
    true_num = (w, isqrt(den*den-w*w))
    app_num = (S, s)
    for y in (c, c, -a, -b):
        app_num = times(app_num, (isqrt(4*S*S-y*y), y))
    h = (2*S)**5
    x, y = (true_num[i]*h-app_num[i]*den for i in (0, 1))
    return 5+isqrt((x*x+y*y)*S*S)//(den*h)



def corner():
    """Raise either short side in 1..1.15 at c>=1.72."""
    boxes = [((S, S, 172*S//100), (115*S//100, 115*S//100, s+1), 0)]
    steps = depth = 0
    while boxes:
        lo, hi, level = boxes.pop()
        steps += 1
        depth = max(depth, level)
        a, b, c = lo
        A, B, C = hi
        gap = max(0, c*c-A*A-B*B)
        hlo = heron_min(lo, hi)
        hhi = 4*A*A*B*B-gap*gap
        assert hlo > 0
        t = isqrt(hlo//(4*S*S-b*b))
        T = isqrt(hhi//(4*S*S-B*B))+1
        # Multiply all derivatives by b times the Heron square root.
        de = s*b*b*(a*a+c*c-B*B)
        m = max(2*B*max(B-t, T-b),
                C*C-a*a-b*b+B*T, A*A+B*B-c*c-b*t,
                A*A-b*b-c*c+B*T, B*B+C*C-a*a-b*t)
        if 1000*de > 2*S*S*(1160*m*S+149*B*(isqrt(hhi)+1)):
            continue
        j = max(range(3), key=lambda i: hi[i]-lo[i])
        m = (lo[j]+hi[j])//2
        assert lo[j] < m < hi[j], (lo, hi)
        boxes.append((lo, hi[:j]+(m,)+hi[j+1:], level+1))
        boxes.append((lo[:j]+(m,)+lo[j+1:], hi, level+1))
    print("obtuse derivative", steps, "max depth", depth, flush=True)


def check():
    boxes = [((S,)*3, (s+1,)*3, 0)]
    count = [0]*5
    depth = 0
    while boxes:
        lo, hi, level = boxes.pop()
        count[0] += 1
        depth = max(level, depth)
        a, b, c = lo
        A, B, C = hi
        if max(a, b) > C or a > B:
            count[1] += 1
            continue
        if (C <= S+S//1000 and max(A, B) <= S+S//1000) or (
                c >= 172*S//100 and max(A, B) <= 115*S//100):
            count[2] += 1
            continue
        area = 25000*(isqrt(3*heron_min(lo, hi))//S-3*S)
        budget = area-sum(fee(l, u) for l, u in zip(lo, hi))
        if budget > 0:
            m = tuple((l+u)//2 for l, u in zip(lo, hi))
            r = sum(y-x for x, y in zip(m, hi))
            t = max(chord(*(m[i:]+m[:i])) for i in range(3))
            bound = (t+(46*t**3)//(1000*S*S)+1 if t*5 <= 3*S
                     else (126*t)//100+1)
            if budget > 116000*bound+290000*r:
                count[3] += 1
                continue
        count[4] += 1
        i = max(range(3), key=lambda j: hi[j]-lo[j])
        m = (lo[i]+hi[i])//2
        assert lo[i] < m < hi[i], (lo, hi)
        boxes.append((lo, hi[:i]+(m,)+hi[i+1:], level+1))
        boxes.append((lo[:i]+(m,)+lo[i+1:], hi, level+1))
    print("triangles", count, "max depth", depth)


if __name__ == "__main__":
    corner()
    check()
