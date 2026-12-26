"""Search for the ten signed tests. Replay with chain.py without SciPy."""
import json
import numpy as np
from scipy.optimize import linprog
from chain import (Khi, glo, W, Z, MASS, UNIT, PATH, cases, validate, optimize,
                   overlap, system)


def separator(r,n,box,links):
    levels=sorted({0,MASS//2,MASS} | {
        x for _,_,a,b in box for x in [a,b,MASS-a,MASS-b]})
    size=len(levels)
    shape=(size,)*r
    indices=np.indices(shape).reshape(r,-1).T
    X=np.array(levels)[indices]
    good=X[:,-1]<=X[:,-2]
    if r==4:
        good&=np.sort(X[:,:-1],axis=1)[:,-2:].sum(1)<=MASS
    else:
        good&=X[:,:-1].max(1)<=MASS//2
    valid=np.where(good)[0]
    X=X[valid]
    prev=indices[valid].copy()
    low=prev.copy()
    low[:,:-1]=np.minimum(low[:,:-1],low[:,1:])
    back=np.ravel_multi_index(low.T,shape)
    F=((X**2).sum(1)-(X[:,1:]*X[:,:-1]).sum(1)-X[:,-1]*MASS)/MASS**2
    pen=2*(X[:,:-1]**2).sum(1)/MASS**2
    cuts={}
    for i,u,a,b in box:
        cuts.setdefault(i+n,[]).append((X[:,u]<a)|(X[:,u]>b))

    def dp(w):
        past=[]
        work=np.empty(shape)
        for j,v in enumerate(w):
            if j>0:
                work.fill(-1e9)
                work.ravel()[valid]=val
                for t in range(r):
                    np.maximum.accumulate(work,axis=t,out=work)
                val=work.ravel()[valid if links[j-1] else back]+v*F
            else:
                val=pen+v*F
            for sub in cuts.get(j,[]):
                val[sub]=-1e9
            past.append(val)
        p=val.argmax()
        path=[p]
        for j in range(n-2,-1,-1):
            u=prev[p] if links[j] else low[p]
            p=np.argmax(np.where(np.all(prev<=u,axis=1),past[j],-1e10))
            path.append(p)
        return val.max(),F[path[::-1]],pen[p]
    return dp


def solve(r,n,box):
    sites,cuts,cells,points,links=system(r,n)
    dp=separator(r,n,box,links)
    m=len(cells)
    def integral(x):
        return np.array([overlap(x%W,a,d)/d for a,d,_ in cells])
    def kernel(x):
        return integral(x)-.25
    co=np.array([kernel(t)+kernel(-t) for t in points])
    rows=[np.eye(m)[i] for i in range(m)]
    rhs=[d/W*glo/Khi-.000001 for a,d,s in cells]
    for a in cuts:
        for x in (a-Z,a,a+Z):
            if x%W not in sites:
                rows.append(-kernel(x))
                rhs.append(-.000001)
            rows.append(kernel(x)+kernel(x+Z))
            rhs.append(.999999)
    eq=np.array([[float(t==s) for a,d,s in cells] for t in sites])
    for _ in range(100):
        sol=linprog(np.zeros(m),np.array(rows),np.array(rhs),eq,np.ones(4),
                    bounds=(-10,10),method='highs')
        assert sol.success
        cost,F,start=dp(co@sol.x)
        if cost<.08385:
            weights=np.rint(sol.x*UNIT).astype(int).tolist()
            for row in eq:
                q=np.where(row>0)[0]
                weights[q[0]]+=UNIT-sum(weights[i] for i in q)
            flags,coeff=validate(r,n,weights)
            assert optimize(r,n,box,flags,coeff,2*UNIT)*1000<84*UNIT*MASS**2
            return weights
        rows.append(F@co)
        rhs.append(.0838-start)
    raise ArithmeticError('No verified proposal found')


if __name__=='__main__':
    out=[]
    for r,n,b in cases():
        out.append(solve(r,n,b))
        print(r,n,len(out),flush=True)
    PATH.write_text(json.dumps(out,indent=1)+'\n')
