"""Exact arithmetic and an independent sparse check of SplitPeaks.md.

The rank test checks the window indices for one large Pell member.
The proof for all sufficiently large members is analytic. No numerical
evaluation of a doubly exponentially small mass is needed.
"""
from bisect import bisect_left
from fractions import Fraction as Q
from math import gcd

assert __debug__
l = 78959
p = 21728
assert gcd(l, p) == 1
a, b = 39*(Q(p, l)-Q(1, l*l))-9, 39*(Q(p, l)+Q(1, l*l))-9
assert 0 < a and a*a < 3 < b*b
eps = Q(1, 100)
for t in (Q(275, 1000), Q(276, 1000)):
    assert eps*(t-Q(1, 4))-Q(5, l) > Q(1, 10000)
    for w in (1, 2):
        assert eps*abs(t-Q(w, 4))+Q(5, l) < Q(25, 10000)
assert 6*Q(1001, 100)*Q(25, 10000) < Q(16, 100)

M, k = 3, 4
for _ in range(7):
    M, k = 7*M+12*k, 4*M+7*k
N = 2*M*k
Z = 2*k*((3*k+9*M)//39)
T = Z-1
assert T*T % N == 1 and (T*Z-Z) % N == 0
assert abs(Q(T, N)-Q(p, l)) < Q(1, l*l)
c = 11*N//100 + 1234567
starts = [c, c+Z, N-c-Z-l, N-c-l]
assert starts == sorted(starts)
gaps = [(starts[(i+1)%4]-starts[i]) % N for i in range(4)]
assert gaps[0] == gaps[2] == Z
assert max(gaps[1::2])+10*l < T and 2*min(gaps) > Z+10*l

# Prefix masses in order type only. The only mixed prefix comparison
# is v_j < u_j < v_(j+1) for j<l (v_1 = u_0 = 0).
A = 2*l
def first(i):
    return 2*i

def second(i):
    return 0 if i == 0 else A if i == l else 2*i+1

def primitive(i):
    cycles, i = divmod(i, N)
    count = bisect_left(starts, i)
    base = (4*cycles+count)*A
    if count and i < starts[count-1]+l:
        j = i-starts[count-1]
        base -= A
        if count == 1:
            return base+first(j)
        if count == 2:
            return base+second(j)
        if count == 3:
            return base+A-second(l-j)
        return base+A-first(l-j)
    return base

def win(i, h):
    return primitive(i+h)-primitive(i)-A

def center(j):
    return (c+j)*T % N

centers = sorted([center(j) for j in range(l+2)] +
                 [N-1-center(j) for j in range(l+2)])
assert min((centers[(i+1)%len(centers)]-x) % N
           for i, x in enumerate(centers)) > 10*l
assert all(min((x-y) % N, (y-x) % N) > 10*l
           for x in centers for y in starts)
nonbinary = 0
for j in range(1, l+1):
    u, v = first(j), second(j-1)
    for r, value in zip((-1, 0, 1), (u, v-u, A-v)):
        m = c+j+r*T
        assert win(m, T) == win(-m-T, T) == value
        nonbinary += 2*(value not in (0, A))
    # Only the cuts between two nonzero entries of a triple matter.
    for offset in (0, 1):
        if (j == l and offset == 0) or (j == 1 and offset == 1):
            continue
        for end in (center(j)+offset, -center(j)-offset):
            for i in (end, end-T):
                q = (i*T) % N
                assert primitive(q+1) > primitive(q)
            for i in (end, end-Z):
                assert win((i*T) % N, Z) > 0

# Count every nonbinary short window and check every long window,
# including the gaps between consecutive change points.
for h in (T, Z):
    changes = sorted({(x+j-d) % N for x in starts
                      for j in range(1, l+1) for d in (0, h)})
    count = 0
    for i, m in enumerate(changes):
        y = win(m, h)
        if h == Z:
            assert 0 <= y <= A
        elif y not in (0, A):
            count += (changes[(i+1)%len(changes)]-m) % N
    if h == T:
        assert count == nonbinary
print('SplitPeaks rational inequalities passed')
print(f'Pell grid N={N}, {nonbinary} nonbinary short windows, all cuts passed')
