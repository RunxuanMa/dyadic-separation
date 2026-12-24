"""Check the displayed atlas and score transitions independently of the cover.
Uses Python's standard library. Decimal tests detect transcription errors.
The rigorous sign tests are in the supplement programs.
"""
from decimal import Decimal as D, getcontext
from itertools import combinations, product
from pathlib import Path
import re

getcontext().prec = 70
ZERO, ONE, HALF = D(0), D(1), D('0.5')
EPS = D('1e-28')
O, K, Y, Z = (ZERO, ZERO), (ONE, ZERO), (ZERO, ONE), (ONE, ONE)
C = [O, K, Y, Z]


def root(x):
    assert x >= -D('1e-57'), x
    return max(x, ZERO).sqrt()


def isolate(f, l, r):
    l, r = D(l), D(r)
    assert f(l) * f(r) < 0
    sign = f(l) > 0
    for _ in range(212):
        m = (l + r) / 2
        if (f(m) > 0) == sign:
            l = m
        else:
            r = m
    return (l + r) / 2


def dist(p, q):
    return root(sum((x-y)**2 for x, y in zip(p, q)))


def score(sites):
    return sum(dist(p, q) for p, q in combinations(sites, 2))


def sites(n, i, t):
    a = 1-t
    if n == 2:
        return [O, Z]
    if n == 3:
        u = ZERO if i == 1 else root(t*t-1)
        return [O, (ONE, u), (u, ONE)]
    if n == 4:
        return C
    if n == 9:
        u = a/2
        if i == 1:
            pt = (t, ZERO)
        elif i == 2:
            pt = (u, root(t*t-u*u))
        else:
            pt = ((a+root(2*t*t-a*a))/2,)*2
        return C+[(a,ZERO),(a,ONE),(ZERO,a),(ONE,a),pt]
    if i == 1:
        marks = [(t,ZERO),(a,ZERO),(ONE,t),(ONE,a),(a,ONE),(t,ONE),(ZERO,a),(ZERO,t)]
        indices = {5:[0],6:[0,4],7:[0,2,5],8:[0,2,4,6]}
        return C+[marks[k] for k in indices[n]]
    h, b = root(t*t-HALF**2), root(2*t-1)
    if i == 2:
        return C+[(HALF,h),(HALF,1-h),(h,HALF),(1-h,HALF)][:n-4]
    L = 1-b
    if n == 6:
        A = [O,(t,ZERO),(ONE,b),Z]
        if i == 3:
            return A+[Y,(HALF,1-h)]
        if i == 4:
            r = root(t*t/(1+L*L)-HALF**2)
            return A+[Y,(HALF-L*r,(1+b)/2-r)]
        if i == 5:
            return A+[(a,ONE),(ZERO,L)]
        if i == 6:
            r = root(t*t/(1+t*t)-HALF**2)
            return [O,Y,(t,ONE),(ONE,L),(1-root(t*t-L*L),ZERO),(t/2+r,HALF-t*r)]
        if i == 7:
            def y(x):
                return 1-2*x+3*x*x/2
            x = isolate(lambda v:v*v+y(v)**2-t*t,'.4049','.406')
            return [O,(ZERO,1-root(t*t-(1-x)**2)),(1-x,ONE),(ONE,1-y(x)),(2*x,ZERO),(x,y(x))]
        v = 1-2*h
        c = root(t*t-v*v)
        return [K,Z,(v,ZERO),(root(t*t-(1-c)**2),ONE),(ZERO,c),(1-h,HALF)]
    assert n == 7
    if i == 3:
        return [Y,Z,(b,ZERO),(L,ZERO),(ZERO,a),(ONE,a),(HALF,1-h)]
    if i == 4:
        c = t+b
        x = 1-root(t*t-(1-c)**2)
        y = (1-root(t*t-x*x))/2
        return [O,(t,ZERO),(ONE,b),(ONE,c),(x,ONE),(ZERO,2*y),(root(t*t-y*y),y)]
    u = L/2
    q = (u,root(t*t-u*u)) if i == 5 else (u+root(t*t/2-u*u),)*2
    return [O,Z,(ZERO,L),(L,ZERO),(ONE,a),(a,ONE),q]


def equivalent(A, B, tol):
    for flip, sx, sy in product([False, True], repeat=3):
        def image(p):
            x, y = p[::-1] if flip else p
            return (1-x if sx else x, 1-y if sy else y)
        if all(any(dist(image(p),q)<tol for q in B) for p in A):
            return True
    return False


def main():
    panels = (Path(__file__).resolve().parents[1]/'papers/square/UnitSquareDistances.tex').read_text().split(r'\begin{scope}')[1:]
    assert len(panels) == 25
    ties = {(6,4):('.58212344885573','.58212344885575'),
            (6,7):('.595179839740737','.595179839740739'),
            (7,4):('.52835846058470','.52835846058472')}
    drops = {(6,2):'.083448759',(6,5):'.036411699',(7,2):'.116955762'}
    crossing = {}
    for (n,i),(lo,hi) in ties.items():
        def difference(t):
            return score(sites(n,i,t))-score(sites(n,i+1,t))
        assert difference(D(lo))>0>difference(D(hi))
        crossing[n,i] = isolate(difference, lo, hi)
    d = root(2-root(D(3)))
    v = root(D(2))
    ends = {2:[v],3:[ONE,root(D(6))-v],4:[ONE],5:[HALF,1/v],
            6:[HALF,(root(D(7))-1)/3,
               isolate(lambda t:2*root(t*t-HALF**2)+root(2*t-1)-1,'.581','.582'),
               crossing[6,4],2-v,isolate(lambda t:9*t**3-3*t*t+7*t-5,'.595','.5951'),
               crossing[6,7],root(D(13))/6],
            7:[HALF,d,5-2*root(D(5)),crossing[7,4],(1+v-root(2*v-1))/2,4-2*root(D(3))],
            8:[HALF,d],9:[ONE/3,v-1,HALF]}
    for n, limits in ends.items():
        left = ZERO
        for i,right in enumerate(limits,1):
            panel = panels.pop(0).split(r'\end{scope}')[0]
            t = D(re.search(r'\$t=([\d.]+)\$',panel)[1])
            assert left<t<right
            points = [tuple(map(D,p)) for p in re.findall(r'\(([\d.]+),([\d.]+)\) circle',panel)]
            assert len(points)==n and equivalent(points,sites(n,i,t),D('8e-9')), (n,i)
            drawn = {frozenset(((D(x),D(y)),(D(u),D(w)))) for x,y,u,w in
                     re.findall(r'\(([\d.]+),([\d.]+)\)--\(([\d.]+),([\d.]+)\)',panel)}
            active = {frozenset((p,q)) for p,q in combinations(points,2) if abs(dist(p,q)-t)<D('2e-8')}
            assert drawn == active, (n,i,drawn ^ active)
            for s in [left,t,right]:
                A = sites(n,i,s)
                assert all(-EPS<=x<=1+EPS for p in A for x in p)
                assert min(dist(p,q) for p,q in combinations(A,2))>=s-EPS, (n,i,s)
            if i<len(limits):
                B = sites(n,i+1,right)
                delta = score(A)-score(B)
                assert abs(delta-D(drops.get((n,i),'0')))<D('5.1e-10'), (n,i,delta)
                assert equivalent(A,B,EPS) == ((n,i) not in drops and (n,i) not in ties), (n,i)
            left = right
        print(f'{n} sites, {len(limits)} panels checked')
    print('PASS. All 25 panels, all transitions, three jumps and three crossing brackets.')


if __name__ == '__main__':
    main()
