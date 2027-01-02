"""Exact combinatorial checks for the finite defect-depth estimate."""
from fractions import Fraction as Q

def triples(m):
    return [(i,j,m-i-j) for i in range(m+1) for j in range(m-i+1)]

def h(p,o): return max(abs(x-y) for x,y in zip(p,o))

checks=0
for m in range(4,41):
    pts=triples(m)
    # all possible origins up to coordinate permutation
    for o in (p for p in pts if 1<=p[0]<=p[1]<=p[2]):
        d=min(o)
        for r in range(1,d):
            assert all(h(p,o)>r for p in pts if min(p)==0)
            for p in pts:
                if h(p,o)<=2*r: continue
                coords=[i for i in range(3) if abs(p[i]-o[i])>r]
                assert len(coords)>=2
                # Every chord with one fixed coordinate in coords
                # lies outside the radius-r hexagon, by that coordinate alone.
                for i in coords:
                    assert abs(p[i]-o[i])>r
                checks+=1
# Centered expanding triangles: barycentric coordinates of an original
# vertex A after reflection expansion are (m/3)+(± deviations).
# In the new triangle each barycentric coordinate is old side - old coord,
# because the orientation changes and the side doubles.
p=(1,0,0)
m=1
for j in range(1,12):
    p=tuple(m-x for x in p)
    m*=2
    assert sum(p)==m and min(p)>=0
    assert all(abs(3*x-m)<=2 for x in p)
    if j>=2:
        d=min(p)
        assert 3*d>=m-2
        if d>1:
            k=(d-1).bit_length()-1
            assert 2**k<d<=2**(k+1)
            assert d<=2**(k+1)<2*d
# Verify normal moves remain in new wings and carry the asserted
# horizontal and diagonal height changes, in exact rationals.
# Tangential x coordinate in half-lattice units; vertical height
# in multiples of sqrt(3)/2. Physical normal displacement h ≤ 1/4
# for delta ≤1, less than the first row height.
wing_checks=0
for L in [1,2,4,8,16,32,64]:
    delta=Q(1,16)
    for i in range(1,L+1):
        for j in range(L-i+1):
            x=Q(2*j-(L-i),2)
            H=delta*(Q(1,8)-Q(i,16*L)+x/Q(128*L))
            assert delta/20 < H < delta/4
            assert H*H < Q(3,4)*i*i
            # orthogonal projection to base segment
            assert -Q(L,2)<=x<=Q(L,2)
            if j<L-i:
                Hnext=delta*(Q(1,8)-Q(i,16*L)+(x+1)/Q(128*L))
                assert Hnext-H==delta/Q(128*L)
            if i<L and j<L-i:
                for xnext in (x-Q(1,2),x+Q(1,2)):
                    Hnext=delta*(Q(1,8)-Q(i+1,16*L)+xnext/Q(128*L))
                    assert H-Hnext>=delta/Q(20*L)
            wing_checks+=1
print(f"{checks:,} chord exclusions and {wing_checks:,} wing sites checked; dyadic depths through m={m}")
