"""Optional proposals for wall.py. Only the integer replay is used as a proof."""
import json
import gzip
import numpy as np
from scipy.optimize import linprog
from generate import propose
from wall import (B, Z, W, Q, UNIT, FILE, TARGET, Khi, glo, geometry, split,
                  crossing, reflected, columns, leaf, symmetric)


def crossing_tree(t,y):
    mid,table=geometry(t,y,cross=True)
    def solve(box,depth):
        hint=propose(t,mid,table,box,target=TARGET)
        if hint is not None and leaf(t,mid,table,box,hint,target=TARGET):
            return [-1,hint]
        if depth>=32:
            raise ArithmeticError((t/W,y/W,box))
        size=[(b-a)*.4**(i//2) for i,(a,b) in enumerate(box)]
        op=int(np.argmax(size))+1
        if len(box)<6 and max(size)<.28*.4**(len(box)//2-1)*max(v for _,v in box[-2:]):
            op=0
        return [op]+[solve(nextbox,depth+1) for nextbox in split(box,op)]
    return solve([(0,B//2)]*2,0)


def pair(t,double):
    sizes,table=columns(t,double)
    w=np.array([v for block,d in table for v in block],dtype=float).T
    rows=[]
    rhs=[]
    i=0
    for block,d in table:
        for j in range(len(block)):
            a=np.zeros(w.shape[1])
            a[i+j:i+min(j+4,len(block))]=1
            rows.append(a)
            rhs.append(d/W*glo/Q-1e-7)
        i+=len(block)
    for n in sizes:
        a,w=w[:n],w[n:]
        s=a[0]
        rows.append(s)
        rhs.append(TARGET/Q/len(sizes)-1e-5)
        for x in a[1:]:
            rows.append(x-s)
            rhs.append(4*TARGET/Q/len(sizes)-1e-5)
            s=s+x
    s=linprog(-np.ones(w.shape[1]),np.array(rows),rhs,bounds=(0,None))
    assert s.success and -s.fun>Khi/Q
    proposal=np.floor(s.x*UNIT).astype(int).tolist()
    symmetric(t,double,proposal)
    return proposal


if __name__=='__main__':
    weights=[pair(t,False) for t in reflected()]
    two=pair(Z//2,True)
    data=[crossing_tree(t,y) for t,y in crossing()]
    FILE.write_bytes(gzip.compress(json.dumps([data,weights,two],
        separators=(',',':')).encode(),mtime=0))
