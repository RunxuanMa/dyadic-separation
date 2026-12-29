"""Rational stress tests for RowIslands, RowRepair and PowerWindow.

No claim of an effective m threshold. The sampled displacements need not
come from an optimizer. Units are physical unless explicitly normalized.
"""
from fractions import Fraction as Q
from itertools import product

# Every exponent test below is in thousandths of a power of m.
d, area, eta = 1, 200, 1
assert d+eta+area < 800                   # disks in the middle
assert 2*d+3*area+140 < 1000-area         # trimmed slant and turn lines
assert max(2*d,2*d+eta)+150 < 200          # reflected comparisons
assert max(2*d,2*d+eta)+20 < 24            # retained runs
assert 24+200 < 1000-area
assert 150-24 > 100 and 140 > 100
assert d < 20
assert 3*59*51 < 9100
assert Q(91,100)+Q(204,10**5)<Q(92,100)
assert 3*Q(131,100)*10**5 < 5*10**5
assert (Q(1,2)+Q(1,1000))**2 * (1+Q(59,100)**2) < Q(59,100)**2

# Pythagorean slopes. The test rounds the target correction UP,
# avoiding evaluation of square roots in a horizontal repair.
def step(k):
    t=Q(k,2000)
    return 2*t/(1+t*t), 2*t*t/(1+t*t)  # y, h(y)

def check_step(y,h,b,c):
    assert (1-h)**2+y*y == 1
    assert 1-b*h+c > 0 and (1-b*h+c)**2+(b*y)**2>=1
    assert c<=Q(1001,1000)*(1-b)*y*y/2

def row_case(vals,lam,cut,location):
    b=1-lam
    ys,hs=zip(*(step(k) for k in vals))
    # h(y)-y^2/2 = h(y)^2/2. An upper correction for h<=1e-4.
    cs=[b*lam*h*(1+2*h) for h in hs]
    for y,h,c in zip(ys,hs,cs):
        check_step(y,h,b,c)
    C=sum(cs)
    sigma=sum(hs)*cut
    target=(1-3*lam)*sigma
    free=sum(hs)-sigma
    # Put every available bit of slack in one position.
    unused=[Q(0)]*(len(vals)+2)
    unused[location]=free
    need=max(0,C-b*sigma+target)
    assert need<=b*free
    q=[Q(0)]*len(unused)
    q[location]=need
    x=unused[0]
    v=-q[0]
    assert b*x+v>=0
    for j,(h,y,c) in enumerate(zip(hs,ys,cs)):
        dx=unused[j+1]-h
        dv=c-q[j+1]
        assert (1+b*dx+dv)**2+(b*y)**2>=1
        assert 1+b*dx+dv > 0
        x+=dx
        v+=dv
        assert abs(v)<=C
    assert b*x+v<=-target
    z=-C/2
    for c in cs:
        z+=c
        assert abs(z)<=C/2
    assert z==C/2

rows=0
for vals in product((0,1,-4),repeat=3):
    for lam,cut,loc in product((Q(1,10**6),Q(1,100)),(Q(0),Q(1,7),Q(999,1000),Q(1)),range(5)):
        row_case(vals,lam,cut,loc)
        rows+=1

# Worst allowed horizontal displacement for slant compensation, using
# f''(x) = -(1-(1/2+x)^2)^(-3/2); bound absolute value by two.
assert (1-Q(501,1000)**2)**3*4 > 1
turns=0
for D in range(5,65):
    for p in range(2,D-1):
        q=D-p
        for i,j in product(range(1,min(5,p)),range(1,min(5,q))):
            assert i+(q-j)+(p-i)+j == D
            assert i-(q-j)+(p-i)-j == p-q
            turns+=1
# Endpoint reflection and turn parity in a half-step grid.
for m,base in product((100,101),range(2)):
    for left,right in product(range(5),repeat=2):
        # long rows differing by 2*d steps
        for d0 in range(5,14):
            for a in range(2):
                b0=(d0+left+a-right)%2
                turn=d0+left+a-right-b0
                assert turn%2 == 0
                xi=2*(left+a)
                xj=2*(right+b0)
                assert xi-turn == xj-(2*d0-turn)
                assert 2*m-xi+turn == 2*m-xj+(2*d0-turn)
prefix=0
for P in range(1,180):
    size=4*P+20
    for j,parity in product(range(P),range(2)):
        inside=lambda k,level:min(k%size,(-k)%size)<=level+2
        assert inside(parity,j)
        assert not inside(size//2-parity,j)
        if j+1<P:
            for k in (j+2,-j-2,parity):
                assert inside(k+1,j+1) and inside(k-1,j+1)
        prefix+=1
print(f"RowRepair: {rows} rational repairs, {turns} turn paths, {prefix} prefix phases OK.")
