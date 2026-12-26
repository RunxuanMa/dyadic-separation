"""Exact check of the auxiliary interval for the corner tests.

This reconstructs the individual return intervals, without pooling them.
The tie breaker is the lexicographically last increasing tuple of starts.
"""
from geometry import E, L, N, W, Z, T0, Z0, D, Q, Khi, Klo, ghi, glo

X = 55*W//100
MARGIN = 12*W//1000
assert 39*Z0 > 9*D

def intervals(y, sign, second):
    def high(m):
        m %= W
        return (T0-Z)%W <= m <= W-T0 or m == T0+Z

    def group(j):
        return [j-1,j] if high(y+(j-1)*Z) else [j,j+1] if high(y+j*Z) else [j]

    pivot = group(0)
    other = group(max(pivot)+1 if sign>0 else min(pivot)-1)
    charge,avoid,cap = (other,pivot,2) if second else (pivot,other,1)

    def cost(x, block):
        return sum((s*(y+j*Z)-x)%W < E for j in block for s in [-1,1])

    a,b=(T0-Z)%W, W-T0
    endpoints=[a,b,T0+Z]
    grid = {(p-i*Z)%W for p in endpoints for i in range(12)}
    grid.update((s*(y+j*Z)-i*Z)%W for s in [1,-1]
                for j in range(-N,N+1) for i in range(1,12))
    cuts=sorted(x for x in grid if a<=x<=b)
    assert cuts[0]==a and cuts[-1]==b
    segments=[]
    for l,r in zip(cuts,cuts[1:]):
        assert (l+r)%2==0
        m=(l+r)//2
        h=next(i for i in range(1,12) if high(m+i*Z))
        assert h in [7,9,11]
        ok={j:cost(m+j*Z,charge) for j in range(1,h-3)
            if cost(m+j*Z,avoid)==0 and cost(m+j*Z,charge)<=cap}
        choices=[()]+[(i,) for i in ok]+[(i,j) for i in ok for j in ok if i+4<=j]
        best=max(choices,key=lambda p:(sum(ok[i]==0 for i in p),len(p),p))
        for i in best:
            segments.append(((l+i*Z)%W,r-l,ok[i]>0))
    return segments

def overlap(a,n,b,c):
    return sum(max(0,min(a+n,c+i*W)-max(a,b+i*W)) for i in range(-2,3))

def test(y,sgn,second):
    segments=intervals(y,sgn,second)
    free=sum(n for _,n,pay in segments if not pay)
    total=sum(n for _,n,_ in segments)
    assert free >= L-E and total*100>=9*W
    # All paid densities are between g/20 and 3g/4.
    assert Klo*W*20 > ghi*(19*free+total)+10**15*Q*2500
    assert Khi*W*4+10**15*Q*800 < glo*(free+3*total)
    x=X if second else X+Z
    length=sum(overlap(a,n,x-E+MARGIN,x-MARGIN) for a,n,_ in segments)
    assert length*1000>W
    # On a neighborhood of X no free start contributes to w.
    for j in range(4):
        assert not any(overlap(a,n,X-MARGIN-j*Z,X+MARGIN-j*Z)
                       for a,n,pay in segments if not pay)

def check(points):
    edge=[y for t,y in points if t==T0]
    assert max(b-a for a,b in zip(edge,edge[1:]+[W]))*1000 < 7*W
    cases=0
    for y in edge:
        for s in (1,-1):
            if Z-T0 <= (s*y)%W <= W//2-Z or (s*y)%W == W-T0:
                for second in (False,True):
                    test(y,s,second)
                    cases+=1
    return cases

if __name__=='__main__':
    from geometry import vertices
    print('Checked',check(vertices()),'auxiliary interval tests')
