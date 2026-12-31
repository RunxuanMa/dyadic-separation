"""Independent finite checks for CentralRoof, SevenRecovery and PowerTables.

No numerical optimization. Integer coordinates are staggered, both parities.
Check caps by rational intervals, label rows in Z[sqrt(13)] via 6a=sqrt(13)-1.
The analytic proofs, including the uniform large-m assertions, are separate.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

den = 10**35
rt = Q(isqrt(13 * den**2), den)
a, b = (rt-1)/6, (rt-1+Q(1,den))/6
assert a < b and Q(0) < a < b < Q(1,2)
Emin, Emax = 1+(1-b)**2, 1+(1-a)**2
assert Emin < 7*b*b and Emax > 7*a*a
c0,c1 = Q(14033717,10**8), Q(14033718,10**8)
def E(c):
    return c*c+(1+c)**2
assert E(c0)<Emin and E(c1)>Emax
assert 4*16*Emax<100
assert 2/Q('1.30')-2/Q('1.94')>Q('.5')
assert Q('.75')**2+(1-Q('1.733')/28)**2 > Q('1.19')**2

def table(L):
    for j in range(L):
        yield [int(i<=7*j or i-7*j in (2,4,6)) for i in range(28*L+1)]
    for j in range(7*L):
        yield [1 if i<7*L-j else 2 if i<=7*L+j else 0 for i in range(28*L+1)]
def steps(row):
    return [(x,y) for x,y in zip(row,row[1:]) if x!=y]
def cone(A,B):
    # compare all same-column and adjacent-column pairs
    assert all(max(A[max(0,i-1):i+2])<=v for i,v in enumerate(B))

for L in (1,2,3,4,7,13,23,64,128):
    rows=list(table(L))
    assert len(rows)==8*L
    for j,row in enumerate(rows):
        if j:
            cone(rows[j-1],row)
        jumps=steps(row)
        if j<L:
            assert jumps==[(1,0),(0,1)]*3+[(1,0)]
            assert sum(row)==7*j+4
        else:
            assert jumps==[(1,2),(2,0)]
    for i in range(28*L):
        pairs=[(r[i],r[i+1]) for r in rows if r[i]!=r[i+1]]
        if i<7*L:
            assert len(pairs)==2 and set(pairs[0])=={0,1} and pairs[-1]==(1,2)
        elif i<14*L:
            assert pairs==[(2,0)]
        else:
            assert not pairs
    assert max(i for i,x in enumerate(rows[-1]) if x)==14*L-1
print("Seven moving steps and both clocks checked on nine table sizes.")

# Inspect each distinct relative position of two consecutive staggered rows
# within a cell, including ties. Use cell size 32 half-steps, radius 3.
# The integer region label is the number of preceding changes in value.
def row_at(A,time,par):
    n = len(A)-1
    row=[]
    crossings=0
    last=None
    for i in range(par,32*n+1,2):
        j=min(i//32,n-1)
        v,w=A[j:j+2]
        d=i-32*j
        if v!=w:
            u=v if (d<=3+time if v>w else 32-d>3+time) else w
        else:
            u=v
        if last is not None and last!=u:
            crossings+=1
        row.append((u,crossings))
        last=u
    assert steps([z[0] for z in row])==steps(A)
    return row

def compare(X,Y,par,same):
    # row X is at parity par, Y at the opposite parity
    for i,(u,label) in enumerate(X):
        for k in (i+par-1,i+par):
            if 0<=k<len(Y):
                v,ind=Y[k]
                assert v>=u
                if same and v==u:
                    assert label==ind

for A in product(range(3),repeat=4):
    for par in (0,1):
        for t in range(24):
            compare(row_at(A,t,par),row_at(A,t+1,1-par),par,True)
    for B in product(range(3),repeat=4):
        if all(max(A[max(0,i-1):i+2])<=v for i,v in enumerate(B)):
            for par in (0,1):
                compare(row_at(A,24,par),row_at(B,0,1-par),par,False)
print("Staggered rows, label invariance and phase crossings checked.")

# Finite lower-bound checks of the clipped variation with nonmonotone rows.
# Use c=1/8 and 1/7 so that all equalities can also occur.
for k in (7,8):
    xs = [-1,0,1,k//2,k-1,k,k+1,k+2,2*k]
    for ys in product(xs,repeat=5):
        z = [k,*ys,0]
        sq = sum((x-y)**2 for x,y in zip(z,z[1:]))
        if sq>=k*k+2*k+2:
            cut = [min(x,k+1) for x in z]
            assert sum(abs(x-y) for x,y in zip(cut,cut[1:]))>=k+2
print("Clipped row bound checked, including overshoots and nonmonotone rows.")

# The slit junction can include, but need not contain, a central column.
for m in range(127,247):
    for s in range(1,9):
        L=20*s+20
        # measured in column units, L=20rm+20
        for B in (0,1,3):
            for i in range(m+1):
                for j in range(i,min(m+1,i+B+40*s+9)):
                    if 2*j<=m+16:
                        v,w=min(i,m//2),min(j,m//2)
                        assert max(i-v,j-w)<=9
                        assert max(0,w-v-2*(L-9))<=B
print("Even/odd-column seam corrections checked.")
