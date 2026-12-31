"""Finitely check the limiting row orders used by TwoFronts. Python 3."""
from itertools import permutations, product
from fractions import Fraction as Q
from math import isqrt

r = isqrt(13 * 10**50)
h = (7 - Q(r, 10**25)) / 6
a = 1 - h
assert 2*(h-Q(1,10**25)) > 1 and 2*a*a > h*h
assert abs(7*a*a-1-h*h) < Q(1, 10**24)
assert abs(4*(1+h*h)/7-(1+a*a+h*h)/2) < Q(1,10**24)
assert 2*h*a > a and 2*a < 1

def paths(words):
    for word in sorted(set(permutations(words))):
        for signs in product((-1, 1), repeat=len(word)):
            x = [Q(0)]
            for y, sign in zip(word, signs):
                x.append(x[-1] + sign*y)
                if min(x) < 0 or max(x) > 1:
                    break
                if y == a and min(x[-2:]) not in [0, h]:
                    break
            else:
                yield tuple(x[::-1])


assert list(paths((1,h))) == [(a, 1, 0)]
assert list(paths(7*(a,))) == [4*(a, 0)]
print("admissible orders (read from active side)", "a 1 0", "a 0 a 0 a 0 a 0")

# Check exact coordinates, cone order and the two seam types upon dilation.
for m in (1, 2, 7, 23, 67):
    rows = []
    for t in range(m):
        rows.append(tuple(a if min(abs(i-j) for j in range(0,7*m,2*m))<=t
                          else 0 for i in range(28*m+1)))
    for t in range(7*m):
        rows.append(tuple(a if i<7*m-t else 1 if i<=7*m+t else 0
                          for i in range(28*m+1)))
    for p,q in zip(rows,rows[1:]):
        assert all(y>=max(p[max(i-1,0):i+2]) for i,y in enumerate(q))
    for i in range(28*m):
        ds = [abs(row[i]-row[i+1]) for row in rows if row[i]!=row[i+1]]
        assert ds==([a,h] if i<7*m else [1] if i<14*m else [])
    print("width",28*m,"early",m,"late",7*m,"paired seams",7*m)
