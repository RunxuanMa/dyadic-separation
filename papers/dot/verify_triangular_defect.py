"""Exact combinatorial and first-order regression for adjacent triangular vacancies."""
D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def lattice(m):
    return {(i,j) for j in range(m+1) for i in range(m-j+1)}
def add(p,d): return p[0]+d[0],p[1]+d[1]
def dot2(u,v):
    # twice Euclidean dot product in unit triangular axial basis
    return 2*u[0]*v[0]+u[0]*v[1]+u[1]*v[0]+2*u[1]*v[1]

def check(m,holes,P):
    S=P-set(holes)
    broken=[{p[0] for p in holes},{p[1] for p in holes},{sum(p) for p in holes}]
    potential={p for p in S if sum(x in b for x,b in zip((*p,sum(p)),broken))>=2}
    common={p for p in S if all(dot2((p[0]-q[0],p[1]-q[1]),(p[0]-q[0],p[1]-q[1]))==2 for q in holes)}
    assert potential==common and len(common)==2
    absent=set(holes)
    waves=0
    while S:
        wave={}
        for p in S:
            for k in range(6):
                e,f=D[k],D[(k+1)%6]
                if add(p,e) in absent and add(p,f) in absent:
                    wave[p]=add(e,f);break
        assert wave
        # Unnormalized bisector has squared length 3, and its sign constraints
        # are unaffected by normalization or positive site-specific multipliers.
        for p,v in wave.items():
            assert dot2(v,v)==6
            for d in D:
                if add(p,d) in S:
                    assert dot2(v,d)<=0
            i,j=p
            a,b=v
            if i==0: assert a>=0
            if j==0: assert b>=0
            if i+j==m: assert a+b<=0
        absent.update(wave);S.difference_update(wave);waves+=1
        assert waves<=3*m+1
    return waves

if __name__=='__main__':
    total=0;worst=0
    for m in range(4,13):
        P=lattice(m)
        interior={p for p in P if min(*p,m-sum(p))>0}
        for p in interior:
            for d in D[:3]:
                q=add(p,d)
                if q in interior:
                    worst=max(worst,check(m,(p,q),P));total+=1
    print(f"{total} adjacent interior vacancy pairs: exact mobility, wall and peeling checks passed; maximum rounds {worst}.")
