"""Independent bounds for Row price gaps in SeamSplit, plus an exact slit example."""
from fractions import Fraction as Q
from math import isqrt


def bounds(x):
    k=isqrt(int(x*10**40))
    return Q(k,10**20), Q(k+1,10**20)


l13,r13=bounds(13)
h0,h1=(7-r13)/6,(7-l13)/6
a0,a1=1-h1,1-h0
qlo=1-h0*(1-h0)
xlo= bounds((1+h0*h0)/2)[0]
xhi= bounds((1+h1*h1)/2)[1]
assert qlo/2 - Q(".59")*(1-qlo/2)>Q(".009")
assert xlo>Q(".81") and xhi<Q(".82")
assert 1-xlo<h0*a0
assert 2*(1-xhi)-(1+1/h0)*(1-xlo)**2-h1*a1>Q(".01")
assert (a0-Q(".41"))*(h0-Q(".41"))**2/Q(".41")>Q(".001")
assert 2-(1+1/h0)*(1-xlo)>1
assert a0**2/(h1+xhi)>Q(".1")
assert 2*h0*a0>a1
print("unit-step margin",float(qlo/2-Q(".59")*(1-qlo/2)))
print("row coercivity constant 0.001")

# Saturating pair via a side table, using rational lower approximation h0.
# Reverse time and complement to give a zero last column.
def example(k):
    rows=[[1]*(j+1)+[0]*(2*k-2*j-1)+[h0]*(j+1) for j in range(k)]
    rows.append([1]*k + [1 if j%2==0 else h0 for j in range(k+1)])
    lower=[[1-x for x in row[::-1]]+[0]*(2*k) for row in rows[::-1]]
    upper=[p[::-1] for p in lower]
    both=lower+[[1-x for x in row] for row in upper[::-1]]
    assert all(y[i]>=max(x[max(0,i-1):i+2])
               for x,y in zip(both,both[1:]) for i in range(len(y)))
    assert all(sum((x-y)**2 for x,y in zip(row,row[1:]))>=1+h0*h0 for row in both)
    assert max(lower[-1][2*k:])==max(upper[-1][:2*k+1])==0
    assert max(upper[-1])==max(lower[-1])==1
    print("pair width",len(lower[-1])-1,"height",len(both),"center values",
          lower[-1][2*k],upper[-1][2*k])

example(7)
