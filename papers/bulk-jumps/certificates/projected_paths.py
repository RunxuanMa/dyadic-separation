"""Independent elimination and tilted path checks over the rationals.

Full contact vector deletion is compared to deleting paths and, away
from integer widths, to deleting transverse coordinates.  Angles use
D=(4,1)/sqrt(17), so all gamma rows are multiplied by sqrt(17).
"""
from itertools import product, combinations
from sympy import Matrix, Rational as Q, zeros

p = dict(L=4, R=4, B=1, T=1)
tau = dict(L=Q(1,4), R=Q(1,4), B=-4, T=-4)


def kernel(rows, dim):
    return (Matrix.vstack(*rows) if rows else zeros(0,dim)).nullspace()


def positive_span(rows, dim):
    """Union of supports of positive circuits, then the equality kernel."""
    if not rows:
        return set(), kernel([],dim)
    A = Matrix.vstack(*rows)
    basis = A.T.nullspace()
    pos = set()
    if basis:
        B = Matrix.hstack(*basis)
        # Extreme rays in parameter space. B injective makes the cone pointed.
        for I in combinations(range(B.rows),B.cols-1):
            K = B[list(I),:].nullspace()
            if len(K)!=1:
                continue
            x = B*K[0]
            if min(x)>=0 or max(x)<=0:
                pos.update(i for i,w in enumerate(x) if w)
                if len(pos)==B.rows:
                    break
    return pos,kernel([rows[i] for i in sorted(pos)],dim)


def gradient(X, path):
    source, ids, sink = path
    v = zeros(1,len(X))
    v[0,ids[0]] += tau[source]
    v[0,ids[-1]] -= tau[sink]
    for i,j in zip(ids,ids[1:]):
        a,b = X[j][0]-X[i][0], X[j][1]-X[i][1]
        assert 4*a+b>0
        t = Q(4*b-a,4*a+b)
        v[0,i] += t
        v[0,j] -= t
    return p[sink]*v


def paths(X, E, W):
    answer = []
    def extend(l,ids):
        i = ids[-1]
        for j,r in W:
            if r in 'RT' and j==i:
                answer.append((l,ids,r))
        for u,v in E:
            if u==i:
                extend(l,ids+(v,))
    for i,l in W:
        if l in 'LB':
            extend(l,(i,))
    return answer


def tilted(X,E,W,delete_vertices=False):
    P = paths(X,E,W)
    for k in range(len(X)+1):
        pos,K = positive_span([gradient(X,q) for q in P],len(X))
        if not pos:
            return k
        if delete_vertices:
            keep = [q for q in P if all(w[i]==0 for i in q[1] for w in K)]
        else:
            keep = [P[h] for h in sorted(pos)
                    if all(w[i]==w[j] for w in K for i,j in zip(P[h][1],P[h][1][1:]))]
        if keep==P:
            return 'core'
        P = keep
    raise AssertionError


def direct(X,E,W):
    n = len(X)
    for k in range(n+1):
        rows = []
        for i,j in E:
            a = zeros(1,2*n)
            for b in (0,1):
                a[0,2*j+b] = X[j][b]-X[i][b]
                a[0,2*i+b] = X[i][b]-X[j][b]
            rows.append(a)
        for i,l in W:
            a = zeros(1,2*n)
            a[0,2*i+int(l in 'BT')] = 1 if l in 'LB' else -1
            rows.append(a)
        pos,K = positive_span(rows,2*n)
        if not pos:
            return k
        keep = [(i,j) for i,j in E
                if all(w[2*i+b]==w[2*j+b] for w in K for b in (0,1))]
        if E==keep:
            return 'core'
        W = [z for i,z in enumerate(W,len(E)) if i in pos]
        E = keep
    raise AssertionError


def diagonal():
    # Scaled by sqrt(2): these are all subsets of the four unit spokes.
    X = [(0,0),(0,2),(2,0),(2,2),(1,1)]
    W = [(i,k) for i in range(4) for k in ('LR'[i//2],'BT'[i%2])]
    E0 = [(0,4),(1,4),(4,2),(4,3)]
    kinds = set()
    for mask in range(16):
        E = [e for j,e in enumerate(E0) if mask>>j&1]
        k = direct(X,E,W)
        assert k==tilted(X,E,W)==tilted(X,E,W,True)
        kinds.add(k)
        if mask==15:
            assert k=='core'
        if mask==9:
            assert k==1
    assert kinds=={0,1,'core'}
    print("16 noninteger lists: depths 0, 1 and a core, three tests agree")


def splice():
    # All vertical chains, one horizontal chain, end walls only.
    # The remaining geometric contacts are not part of this test.
    X = list(product(range(3),repeat=2))
    E = [(i,j) for i,j in combinations(range(9),2)
         if (j==i+1 and i%3!=2) or (j==i+3 and i%3==1)]
    W = [(3*i,'B') for i in range(3)]+[(3*i+2,'T') for i in range(3)]+[(1,'L'),(7,'R')]
    assert direct(X,E,W)==tilted(X,E,W)==2
    G = lambda z: gradient(X,z)
    h = ('L',(1,4,7),'R')
    r = [h]
    A = 16*G(h)
    z = Q(0)
    for i in range(3):
        v = ('B',(3*i,3*i+1,3*i+2),'T')
        a = ('L',h[1][:i+1]+(3*i+2,),'T')
        b = ('B',(3*i,)+h[1][i:],'R')
        assert G(v)+G(h)/4==G(a)+G(b)/4
        r.extend((a,b))
        A += G(v)
        z += 1+Q(1,4)
    assert A==zeros(1,9)
    assert z+16-Q(3,4)==19
    assert all(q in paths(X,E,W) for q in r)
    print("Integer depth 2, three splices, wall normalization OK")


if __name__ == '__main__':
    diagonal()
    splice()
