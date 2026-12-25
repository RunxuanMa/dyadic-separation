"""Check the atlas, right-hand rates and three worked jet coefficients.
Uses Python's standard library. Decimal tests detect transcription errors.
The rigorous sign tests are in the supplement programs. These finite
differences are regression tests, not proofs of the asymptotic orders.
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


def six_jump_coefficient():
    """Twice the horizontal cost at K in the second six-site jump."""
    v = root(D(2))
    s = 2-v
    z = root(s*s/(1+s*s)-HALF**2)
    Q = (s/2+z, HALF-s*z)
    common = 1+1/v+(1-s)/root(1+(1-s)**2)
    return 2*(common+(1-Q[0])/dist(K,Q))


def check_tables(linear, radical, ties, drops):
    """Match both editions of Theorem 9.1 and the depth table in Corollary 5.3."""
    papers = Path(__file__).resolve().parents[1]/'papers'

    def table(path, label):
        text = (papers/path).read_text(encoding='utf-8')
        body = text.split(r'\label{'+label+'}', 1)[1].split(r'\midrule', 1)[1].split(r'\bottomrule', 1)[0]
        return [[cell.strip() for cell in row.split('&')] for row in body.split(r'\\') if row.strip()]

    en = table('square/UnitSquareDistances.tex', 'sq:orders')
    zh = table('square/UnitSquareDistances-zh.tex', 'sq:orders')
    events = {'tie': '并列', 'jump': '跳跃', 'continuous': '衔接'}
    romans = ('', 'I', 'II', 'III', 'IV', 'V', 'VI', 'VII', 'VIII')
    keys = sorted(linear | radical)
    assert len(en) == len(zh) == len(keys)
    depths = set()
    for (n, i), left, right in zip(keys, en, zh):
        assert left[:-1] == right[:-1]
        number, start, row, power, witness, event = left
        assert int(number) == n and row == r'\mathrm{'+romans[i]+'}' and witness
        kind = 'jump' if (n,i-1) in drops else 'tie' if (n,i-1) in ties else 'continuous'
        assert event == r'\text{'+kind+'}' and right[-1] == r'\text{'+events[kind]+'}'
        assert power == ('1' if (n,i) in linear else '1/2')
        depths.add((n, start, int((n,i) in radical)))
    actual = []
    covered = []
    for counts, ones, zeros in table('polytopes/SeparationPolytopes.tex', 'c:squaredepth'):
        for n in map(int, counts.split(',')):
            covered.append(n)
            for k, entries in enumerate((zeros, ones)):
                if entries != r'\varnothing':
                    actual.extend((n, item.strip(), k) for item in entries.replace(r'\ ', '').split(','))
    assert sorted(covered) == list(range(2,10))
    assert len(depths) == len(keys) and sorted(depths) == sorted(actual)
    print('Both editions of Theorem 9.1 agree with the depths in Corollary 5.3')


def check_rates(ends, ties, drops):
    # Keys use the row entered on the right, even when the endpoint
    # itself belongs to the preceding row.
    linear = {(6,3), (6,5), (6,8), (7,3), (7,5)}
    radical = {(3,2), (5,2), (6,2), (6,4), (6,6), (6,7),
               (7,2), (7,4), (7,6), (8,2), (9,2), (9,3)}
    assert len(linear) == 5 and len(radical) == 12 and linear.isdisjoint(radical)
    assert linear | radical == {(n,i) for n,limits in ends.items()
                                for i in range(2,len(limits)+1)}
    check_tables(linear, radical, ties, drops)
    coefficients = {(5,2): 4/root(D(5)), (6,6): six_jump_coefficient()}
    steps = (D('1e-14'), D('1e-22'))
    for n,i in sorted(linear | radical):
        s = ends[n][i-2]
        # Evaluate both terms with the same labels and the same formula.
        # Taking the left score here would include a nonvanishing jump.
        base = sites(n,i,s)
        base_score = score(base)
        samples = []
        for h in steps:
            assert s < s+h < ends[n][i-1]
            Yh = sites(n,i,s+h)
            scale = h if (n,i) in linear else root(h)
            displacement = max(dist(p,q) for p,q in zip(base,Yh))/scale
            loss = (base_score-score(Yh))/scale
            assert displacement > 0 and loss > 0, (n,i,h,displacement,loss)
            samples.append((displacement,loss))
            if (n,i) in coefficients:
                # An O(h) remainder contributes O(sqrt(h)) after division.
                assert abs(loss-coefficients[n,i]) < 5*scale, (n,i,h,loss)
        tol = D('1e-10') if (n,i) in linear else D('2e-6')
        for coarse,fine in zip(*samples):
            assert abs(coarse/fine-1) < tol, (n,i,coarse,fine)
    print('17 right-hand rates checked at 1e-14 and 1e-22 (12 square roots, 5 linear)')

    # Proposition 5.1 gives an explicit perimeter and an error at most
    # 4 sqrt(h) after subtracting the leading fourth-root term.
    coefficient = root(root(D(2)))
    for h in steps:
        t = 1+h
        rise = root(t*t-1)
        slide = root(2*rise)
        perimeter = 2*t+root(1+(1-slide)**2)
        loss = 2+root(D(2))-perimeter
        assert loss > 0 and abs(loss-coefficient*root(root(h))) <= 4*root(h), (h,loss)
    print('Three coefficient checks passed (five sites, six sites after a jump, trapezoid)')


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
    check_rates(ends, ties, drops)
    print('PASS. All 25 panels, all transitions, three jumps and three crossing brackets.')


if __name__ == '__main__':
    main()
