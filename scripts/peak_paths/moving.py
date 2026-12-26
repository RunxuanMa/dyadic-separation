"""Independent sparse checks of the cut indices in MovingPeak section 5.

No numerical approximation to a distance or to an implicit root is used.
The proof uniform in the Pell index is in the manuscript. This additionally
checks all short and long windows on the specified individual grids.
"""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Assertions are required. Run without -O.")

# Masses of the main clusters in units of A are a + b*p + c*epsilon.
# The two constant terms in the correction triples are collapsed in
# units of W/2. An uncollapsed outer entry is an independent variable.
ZERO=(0,0,0)
ONE=(1,0,0)
P=(0,1,0)
S=(0,1,1)
EPS=(0,0,1)

def neg(a):
    return tuple(-i for i in a)

def add(*args):
    return tuple(map(sum,zip(*args)))

def nonneg(a):
    # All signs used below hold on this whole rectangle.
    return all(1000*a[0]+p*a[1]+e*a[2] >= 0
               for p in (585,586) for e in (0,1))

def positive(a):
    return nonneg(a) and all(1000*a[0]+p*a[1]+a[2]>0 for p in (585,586))

def run(M,k,q):
    N=2*M*k
    assert 3*k*k-M*M==39 and (3*k+9*M)%39==0
    Z=2*k*((3*k+9*M)//39)
    T=Z-1
    assert T*T%N==1 and T*Z%N==Z
    c=(N-3*Z)//2+q
    while not 199*N <= (T*c%N)*1000 <= 201*N:
        c+=1
    assert c-q-(N-3*Z)//2<5000
    y=T*c%N

    def reflect(data):
        a=data.copy()
        a.update({(-1-i)%N:v for i,v in data.items()})
        assert len(a)==2*len(data)
        return a

    main=reflect({c-1:P,c:add(ONE,neg(P)),c+T:S,c+T+1:add(ONE,neg(S))})
    centers=reflect({y:(-2,0,0),(y+T)%N:(-1,0,0)})
    correction=reflect({y-1:(0,1,0),y:(-2,-1,0),y+T:(-1,0,-1),y+T+1:(0,0,1)})
    assert not main.keys() & correction.keys()
    assert add(*main.values())==(4,0,0)
    assert add(*centers.values())==add(*correction.values())==(-6,0,0)

    def win(a,i,h):
        return add(ZERO,*(v for x,v in a.items() if (x-i)%N<h))

    def H(i,h):
        return add(win(main,i,h),neg(ONE))

    expected={}
    for j,(u,v) in enumerate([(P,ZERO),(ONE,S)]):
        vals=(u,add(v,neg(u)),add(ONE,neg(v)))
        for d,f in zip((-1,0,1),vals):
            m=c+j+d*T
            for t in (m%N,(-m-T)%N):
                assert H(t,T)==f and t not in expected
                expected[t]=f
                assert (f not in [ZERO,ONE])==(T*t%N in correction)

    # Partition into all constant blocks of the three window sums.
    # Every nontrivial cut and every exceptional value must be tested
    # on singleton blocks. No sampling between distant changes.
    sizes=[]
    for h in [T,Z]:
        points=set(main)|set(centers)|set(correction)
        starts={a for x in points for a in [(x+1)%N,(x-h+1)%N]}
        if h==T:
            starts.update(a for t in expected for a in (t,(t+1)%N))
        parts=sorted(starts|{0,N})
        sizes.append(len(parts)-1)
        total=0
        for i,r in zip(parts,parts[1:]):
            f,full,part=H(i,h),win(centers,i,h),win(correction,i,h)
            assert full[1:]==(0,0)
            total+=full[0]*(r-i)
            if h==T:
                assert f in (ZERO,ONE) or (r==i+1 and expected[i]==f)
                if part!=full:
                    assert r==i+1 and T*i%N in main
            else:
                assert nonneg(f)
                if part!=full or full[0]<-2:
                    assert r==i+1 and positive(H(T*i%N,Z))
                else:
                    assert full[0]>=-2
        assert total==-6*h
    return N,c,sizes

if __name__=='__main__':
    assert (2-F(586,1000))**2<2<(2-F(585,1000))**2
    M,k=3,4
    tests=blocks=0
    for j in range(1,11):
        M,k=7*M+12*k,4*M+7*k
        if j<4:
            continue
        for a,b in [(1,5),(1,1),(13,7),(52,1)]:
            N,c,sizes=run(M,k,a*k//b)
            blocks+=sum(sizes)
            tests+=1
    print(f'Moving construction: {tests} placements, {blocks} constant blocks, '
          f'all cuts checked, largest N={N}')
