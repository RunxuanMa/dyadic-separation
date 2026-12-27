"""Optional SciPy search. Run with OPENBLAS_NUM_THREADS=1."""
import lzma
import json
from multiprocessing import Pool

import numpy as np
from scipy.optimize import linprog

from five_geometry import (B, W, E, STEPS, ROOT, SCALE, Structure, target, corners,
                           split, special, vertices)
from five_check import leaf,PATH


class Search:
    def __init__(self,vertex):
        self.model = m = Structure(vertex)
        self.cal = None
        self.count = 0
        d = m.zero
        self.c = np.zeros((1+2*STEPS,d+4))
        for i,(p,q,r,s,x) in enumerate(m.terms):
            self.c[i,p] += 1
            self.c[i,q] -= 1
            self.c[i,r] += 1
            self.c[i,s] -= 1
            self.c[i,-1] = 2*x/W
        self.edges = np.zeros((len(m.edges),d+4))
        for i,(p,q,x) in enumerate(m.edges):
            self.edges[i,p] = 1
            self.edges[i,q] = -1
            self.edges[i,-1] = -x/W
        self.bounds = [(u/W,v/W) for u,v in m.bounds]+[(0,None),(0,None),(None,None)]
        self.obj = np.eye(1,d+3,d+2).ravel()
        self.limit = target(m.t)/W*(ROOT/1e8)**2
        self.sides = [self.c[1:STEPS+1],self.c[STEPS+1:]]

    def propose(self,box):
        rows = [self.edges]
        fixed = len(box)//2-1
        for pos,side in enumerate(self.sides):
            cut = np.vstack((side[fixed:],np.zeros(self.c.shape[1])))
            cut[-1,-1] = 2*E/W
            sums = cut.cumsum(axis=0)
            for a in set(box[2*fixed+pos]):
                x = a/B
                r = sums*x*x-(sums-cut)*x
                r[:,-4+pos] = -1
                rows.append(r)
        for x in corners(box):
            a,b = x[0]/B,x[1]/B
            z = self.c[0]*((1-a-b)**2-a*b)
            for j,(s,h) in enumerate(zip(x,x[2:])):
                z += self.sides[j%2][j//2]*(((s-h)/B)**2-h/B*(1-s/B))
            z[-4:-1] = [1,1,-1]
            rows.append(z)
        w = np.vstack(rows)
        res = linprog(self.obj,w[:,:-1],-w[:,-1],bounds=self.bounds,method="highs")
        assert res.success
        if res.fun > self.limit+1e-7:
            return None
        hint = [max(0,int(round(x*SCALE))) for x in res.x[:-3]]
        return hint if leaf(self.model,box,hint) else None

    def walk(self,box,depth=0):
        self.count += 1
        if depth > 12:
            if self.cal is None:
                self.cal = self.model.calibrate()
            if special(box,self.cal):
                return None
        hint = self.propose(box)
        if hint is not None:
            return [-1,hint]
        if depth>=45 or self.count>15000:
            m = self.model
            raise ValueError((m.t/W,m.y/W,m.layer,[(a/B,b/B) for a,b in box],self.cal,self.count))
        widths=[(v-u)*(.45**(i//2)) for i,(u,v) in enumerate(box)]
        op=int(np.argmax(widths))+1
        if len(box)<6 and max(widths)<.29*(.45**(len(box)//2-1))*max(v for _,v in box[-2:]):
            op=0
        return [op]+[self.walk(piece,depth+1) for piece in split(box,op)]


def generate(item):
    i,v = item
    search = Search(v)
    try:
        answer = search.walk([(0,B//2)]*2)
    except ValueError as err:
        print('FAIL',i,err,flush=True)
        return 'fail'
    if search.count>500:
        print('big',i,search.count,flush=True)
    return answer


if __name__=='__main__':
    out = []
    with Pool(4) as pool:
        for i,r in enumerate(pool.imap(generate,enumerate(vertices()))):
            if i%50==0:
                print(i,flush=True)
            out.append(r)
    assert 'fail' not in out
    PATH.write_bytes(lzma.compress(json.dumps(out,separators=(',',':')).encode()))
