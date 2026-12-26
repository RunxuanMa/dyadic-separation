"""Find paths with SciPy. All accepted leaves are verified with integer arithmetic."""
import gzip
import json
import numpy as np
from scipy.optimize import linprog
from geometry import (B, Q, W, glo, Khi, bound, allowed_corner, corners, split,
                      geometry, special, vertices)
from check import UNIT, PATH, leaf

def propose(t,mid,table,box,*,target=None):
    if target is None:
        target=bound(t)
    G=np.array([row for block,_ in table for row in block],dtype=float).T
    C=G[0]
    U,V=G[1:mid+1],G[mid+1:]
    m=len(C)
    cap=[];rhs=[]
    n=0
    for block,d in table:
        for j in range(max(len(block)-3,1)):
            cap.append((n+j,n+min(j+4,len(block))))
            rhs.append(d/W*glo/Q)
        n+=len(block)
    rows=np.zeros((len(cap),m+2))
    for i,(a,b) in enumerate(cap):
        rows[i,a:b]=1
    mat=[rows]
    count=len(box)//2-1
    for pos,T in enumerate((U,V)):
        T=T[count:]
        d=T.cumsum(axis=0)
        for u in set(box[2*count+pos]):
            p=u/B
            row=np.pad(d*p*p-(d-T)*p,((0,0),(0,2)))
            row[:,m+pos]=-1
            mat.append(row)
            rhs.extend([0]*len(T))
    for x in corners(box):
        a,b=x[0]/B,x[1]/B
        c=C*((1-a-b)**2-a*b)
        for j,(s,h) in enumerate(zip(x,x[2:])):
            c=c+(U,V)[j%2][j//2]*(((s-h)/B)**2-h/B*(1-s/B))
        mat.append(np.r_[c,1,1][None,:])
        rhs.append(target/Q-2e-7)
    obj=np.r_[np.ones(m),0,0]
    sol=linprog(-obj,np.vstack(mat),rhs,bounds=(0,None),method='highs')
    if not sol.success or -sol.fun<Khi/Q+2e-6:
        return None
    return [[j,int(a)] for j,a in enumerate(np.floor(sol.x[:m]*(1-1e-7)*UNIT)) if a>0]

def generate(t,y):
    mid,table=geometry(t,y)
    cal=allowed_corner(t,y,mid,table)
    def walk(box,depth):
        if special(box,cal):
            return None
        hint=propose(t,mid,table,box)
        if hint is not None and leaf(t,mid,table,box,hint):
            return [-1,hint]
        if depth>=32:
            raise ValueError((t/W,y/W,box,cal))
        widths=[(v-u)*(.4**(i//2)) for i,(u,v) in enumerate(box)]
        op=int(np.argmax(widths))+1
        if len(box)<6 and max(widths)<.28*(.4**(len(box)//2-1))*max(v for _,v in box[-2:]):
            op=0
        return [op]+[walk(piece,depth+1) for piece in split(box,op)]
    return walk([(0,B//2)]*2,0)

if __name__=='__main__':
    out=[]
    for i,(t,y) in enumerate(vertices()):
        out.append(generate(t,y))
        if i%50==0:
            print(i,flush=True)
    PATH.write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
