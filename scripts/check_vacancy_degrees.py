"""Integer subdivision for the one-vacancy Delaunay bounds."""
from math import isqrt
from itertools import product
assert __debug__

# Squared lengths use 2^-30 as their unit. All other quantities are bounded
# by rounding outward to that same grid. No division of signed floats.
U = 1 << 30
def ceildiv(a,b):
    return -((-a)//b)


def check(long_edges):
    left = tuple(U if j < 3-long_edges else 2*U for j in range(3))
    right = tuple(x*2 for x in left)
    stack = [(left,right,0)]
    count = deepest = 0
    while stack:
        l,r,depth = stack.pop()
        count += 1
        deepest = max(deepest,depth)
        assert depth < 110
        a,b,c = l = (l[0],max(l[:2]),max(l))
        A,B,C = r = (min(r), min(r[1:]), r[2])
        if a>A or b>B or c>C:
            continue
        if 20*C <= 21*U:
            continue
        # Heron polynomial 16*area^2 = 4*p*q-(p+q-r)^2.
        low = min(4*i*j-(i+j-k)**2 for i,j,k in product((a,A),(b,B),(c,C)))
        high = 4*A*B - max(0,a+b-C,c-A-B)**2
        if high*U < a*b*c:
            continue
        low = max(low,3*U**2,ceildiv(a*b*c,U))
        if low > high:
            continue
        dist = isqrt(low//3)-U
        low_h = isqrt(low)
        high_h = isqrt(high)+1
        nA = B+C-a
        nC = a+b-C
        x = ceildiv(nA*U, 2*isqrt(b*c))
        y = nC*U//(2*(isqrt(A*B)+1 if nC >= 0 else isqrt(a*b)))
        beta = max(1367*(x-U//2), min(1104*(U//2-y), max(500*U-950*y,500*U-1000*y)))
        penalty = sigma = 0
        for j in range(3-long_edges,3):
            num = sum(r)-r[j]-l[j]
            cot = ceildiv(num*U, low_h if num>=0 else high_h)
            sigma += cot
            penalty += (12*U+14*(r[j] if cot>=0 else l[j]))*cot
        if (1000000*U*dist >= 307*beta*U+10000*penalty and
            1000*dist >= 154*sum(min(i-U,U) for i in r)+270*sigma):
            continue
        j = max(range(3),key=lambda t:r[t]-l[t])
        assert r[j]-l[j] > 1, (l,r,dist, beta, penalty, sigma)
        m = ((r[j]+l[j])//2,)
        stack.append((l,r[:j]+m+r[j+1:],depth+1))
        stack.append((l[:j]+m+l[j+1:],r,depth+1))
    return count, deepest


for number in range(4):
    print(number, check(number),flush=True)
