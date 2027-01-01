"""Independent numerical checks of the corrected near-wall channel.

Construct the middle row by circle intersections, not horizontal deficit
recursion. Check all plausible pairs, compute a self-stress by vector
resolution, and solve a new linear program for the exact (all-pairs)
score gradient on the entire movable block. Numerical, not interval
proof. Run with OPENBLAS_NUM_THREADS=1.
"""
from collections import defaultdict
from decimal import Decimal as D, getcontext
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
getcontext().prec = 78
s = D(3).sqrt()
al = s / 2
one = D(1)
tol = D('1e-58')


def add(u,v):
    return (u[0]+v[0],u[1]+v[1])


def sub(u,v):
    return (u[0]-v[0],u[1]-v[1])


def mul(v,c):
    return (v[0]*c,v[1]*c)


def square(v):
    return v[0]*v[0]+v[1]*v[1]


def det(u,v):
    return u[0]*v[1]-v[0]*u[1]


def cross(x,y,target):
    delta = sub(y,x)
    mid = mul(add(x,y),D('0.5'))
    v = mul((-delta[1],delta[0]),(one/square(delta)-D('0.25')).sqrt())
    a,b = add(mid,v),sub(mid,v)
    return min((a,b),key=lambda p:square(sub(p,target)))


def support(i):
    if i == 0:
        return 1,-1
    if i == 1:
        return 3,1
    return 2*i-1,1 if i%2 else -1


def mesh(n,h):
    # Labels = twice reference x, vertical row.
    xy = {}
    for r in range(-4*n,4*n+1):
        for j in range(r%2,8*n+1,2):
            xy[j,r] = D(j)/2, al*r + (h if r>0 else 0)
    xy[1,1] = cross(xy[0,0],xy[0,2],xy[1,1])
    for i in range(1,4*n+1):
        xy[2*i,0] = cross(xy[2*i-2,0],xy[support(i)],xy[2*i,0])
    return xy


def contacts(xy,n,h):
    # Any non-neighbor is farther than sqrt(3)-4h.
    edges=[]
    slack = D(2)
    for p,x in xy.items():
        j,r=p
        assert x[0]>=0 and square(sub(x,(D(j)/2,al*r)))<4*h*h
        for q in ((j+2,r),(j-1,r+1),(j+1,r+1)):
            if q not in xy:
                continue
            d=square(sub(xy[q],x))-1
            assert d>=-tol,(p,q,d)
            if abs(d)<tol:
                edges.append((p,q))
            else:
                slack = min(slack,d)
    assert slack > D('1e-34')
    return edges,slack


def stress(xy,n,h):
    stress=defaultdict(D)
    reactions=defaultdict(D)
    total = D(0)
    def bar(p,q,v):
        assert v>0
        assert abs(square(sub(xy[p],xy[q]))-1)<tol
        stress[tuple(sorted((p,q)))] += v
    def ray(p,sign,side,f):
        while abs(p[1]) < 2*n:
            if p[0]==0 and sign<0:
                reactions[p] += f
                sign=1
            q=p[0]+sign,p[1]+side
            bar(p,q,f)
            p=q
    prev=D(0)
    for i in range(2*n+1):
        p=(2*i,0)
        c=support(i)
        d=sub(xy[(2*i+2,0)],xy[p])
        w=sub(xy[c],xy[p])
        if i:
            incoming=mul(sub(xy[p],xy[(2*i-2,0)]),prev)
            k=det(incoming,w)/det(d,w)
            F=det(d,incoming)/det(d,w)
        else:
            k=one/d[0]
            F=-k*d[1]/w[1]
            reactions[p]+=k*d[0]+F*w[0]
        bar(p,(2*i+2,0),k)
        bar(p,c,F)
        if i<n:
            total += k*d[1]*d[1]/(2*h)
        prev=k
        y=abs(w[1])
        side=c[1]
        if i==0:
            ray(c,1,side,F)
        elif i==1:
            ray(c,1,side,F*y/al)
            for j in range(3,4*n,2):
                bar((j,1),(j+2,1),F*(w[0]-y/s))
        else:
            ray(c,-1,side,F*(y/s-w[0]))
            ray(c,1,side,F*(y/s+w[0]))
    eq = defaultdict(lambda:(D(0),D(0)))
    for (p,q),f in stress.items():
        v=mul(sub(xy[q],xy[p]),f)
        eq[p]=add(eq[p],v)
        eq[q]=sub(eq[q],v)
    for p,f in reactions.items():
        eq[p]=sub(eq[p],(f,D(0)))
    err=max(square(v) for (j,r),v in eq.items() if j<=2*n+2 and abs(r)<=n+1)
    assert err.sqrt()<tol,(n,err)
    return total,min(stress.values()),err.sqrt()


def forces(xy,n,edges):
    moving=[p for p in xy if p[0]<=2*n and abs(p[1])<=n]
    indices={p:i for i,p in enumerate(moving)}
    x=np.array(list(xy.values()),dtype=float)
    score=np.empty((len(moving),2))
    for i,p in enumerate(moving):
        a=np.array(xy[p],dtype=float)-x
        d=np.sqrt((a*a).sum(axis=1))
        d[d==0]=1
        score[i]=(a/d[:,None]).mean(axis=0)
    # D maps full contact pressures to body forces on movable points.
    rows,cols,values,inputs=[],[],[],[]
    for p,q in edges:
        if p not in indices and q not in indices:
            continue
        k=len(inputs)
        for a,b in ((p,q),(q,p)):
            if a in indices:
                j=2*indices[a]
                rows.extend((j,j+1))
                cols.extend((k,k))
                values.extend(sub(xy[b],xy[a]))
        inputs.append(float(q not in indices or p not in indices))
    for p,i in indices.items():
        if p[0]==0:
            rows.append(2*i)
            cols.append(len(inputs))
            values.append(-1)
            inputs.append(1.)
    R=sparse.csc_matrix((np.array(values,float),(rows,cols)),shape=(score.size,len(inputs)))
    # Minimize total exterior load for gradient divided by n_N.
    sol=linprog(inputs,A_eq=R,b_eq=score.ravel(),options={
        'dual_feasibility_tolerance':1.e-9,'primal_feasibility_tolerance':1.e-9})
    assert sol.success,sol.message
    res=abs(R@sol.x-score.ravel()).max()
    # Strict dual interior with all contacts carrying at least 1e-4.
    shift=0.0001
    shifted=linprog(inputs,A_eq=R,b_eq=score.ravel()-shift*np.array(R.sum(axis=1)).ravel())
    assert shifted.success,shifted.message
    assert abs(R@(shifted.x+shift)-score.ravel()).max()<1.e-6
    return len(moving),sol.fun/len(xy),res


def run(n,epsilon='0.02',check_lp=True):
    h=D(epsilon)/n
    xy=mesh(n,h)
    edges,gap=contacts(xy,n,h)
    work,tiny,err=stress(xy,n,h)
    print(n,'points',len(xy),'edges',len(edges),'gap %.3g'%gap,'work %.10g'%work,
          'min %.3g'%tiny,'equilibrium %.3g'%err,flush=True)
    if check_lp:
        k,m,res=forces(xy,n,edges)
        print('free',k,'least exterior force %.8g'%m,'res %.3g'%res,flush=True)


if __name__=='__main__':
    for n in (4,8,12,16,24,32,48):
        run(n,check_lp=n<=24)
    for epsilon in ('0.003','0.08'):
        for n in (5,7,11,15):
            run(n,epsilon)
