"""Certify the contact deletion algorithm on rational planar data.
Coordinates are multiplied by a common positive scale. Each supporting
half-plane is a*x+b*y >= c. The certificate contains exact rational velocities
and nonnegative decompositions, with no optimization code in the verifier.
"""
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

PATH = Path(__file__).with_name("depth.json")
C = [(0,0),(2,0),(2,2),(0,2)]
M = [(1,0),(1,2),(0,1),(2,1)]
def square(b):
    return [(1,0,0),(-1,0,-b),(0,1,0),(0,-1,-b)]

cases = {
    "square-2-diameter": (square(1), [(0,0),(1,1)], 2, "locked"),
    "square-2-horizontal": (square(2), [(0,1),(2,1)], 4, 1),
    "square-3": (square(2), C[:3], 4, 1),
    "square-4": (square(2), C, 4, "locked"),
    "square-5-regular": (square(3), [(0,0),(3,0),(0,3),(3,3),(1,0)], 1, 0),
    **{"square-"+str(n):(square(2),C+M[:n-4],1,1) for n in range(5,9)},
    "square-9": (square(3),[(0,0),(3,0),(0,3),(3,3),(1,0),(2,0),(2,3),(0,2),(3,2)],1,1),
    "trapezoid-3": (square(2)[:1]+square(2)[2:]+[(-2,-1,-4)],[(0,0),(2,0),(0,2)],4,2)
}

def need(p):
    if not p:
        raise ValueError("incorrect deletion witness")

def initial(data):
    walls,points,s2,_ = data
    n = len(points)
    E,W = [],[]
    for i,(x,y) in enumerate(points):
        for a,b,c in walls:
            val = a*x+b*y-c
            need(val>=0)
            if val==0:
                row = [0]*(2*n)
                row[2*i:2*i+2]=[a,b]
                W.append(row)
    for i,j in combinations(range(n),2):
        d = [a-b for a,b in zip(points[i],points[j])]
        dist = sum(x*x for x in d)
        need(dist>=s2)
        if dist==s2:
            A=[0]*(2*n)
            D=[]
            for k in (0,1):
                row=[0]*(2*n)
                row[2*i+k],row[2*j+k]=1,-1
                D.append(row)
                A[2*i+k],A[2*j+k]=d[k],-d[k]
            E.append((A,D))
    need(bool(E))
    return E,W

def dot(r,v):
    return sum(x*y for x,y in zip(r,v))

def neg(r):
    return [-x for x in r]

def step(E,W,v,prove):
    rows=[A for A,D in E]+W
    need(all(dot(r,v)>=0 for r in rows))
    R,T=[],[]
    forced=0
    for A,D in E:
        if dot(A,v)==0:
            prove(rows,neg(A))
            forced+=1
            if all(dot(r,v)==0 for r in D):
                for r in D:
                    prove(rows,r)
                    prove(rows,neg(r))
                R.append((A,D))
    for r in W:
        if dot(r,v)==0:
            prove(rows,neg(r))
            T.append(r)
    status="open" if forced==0 else "locked" if len(R)==len(E) else "continue"
    return R,T,status

def verify(data,proof):
    E,W = initial(data)
    for k,(vec,witnesses) in enumerate(proof):
        need(len(vec)==2*len(data[1]))
        v=list(map(F,vec))
        q=iter(witnesses)
        def prove(rows,r):
            ans=[F(0)]*len(v)
            for j,coef in next(q):
                c=F(coef)
                need(type(j) is int and 0<=j<len(rows) and c>=0)
                ans=[x+c*y for x,y in zip(ans,rows[j])]
            need(ans==r)
        E,W,status=step(E,W,v,prove)
        need(next(q,None) is None)
        if status!="continue":
            need(k==len(proof)-1)
            result=k if status=="open" else "locked"
            need(result==data[3])
            return result
    raise ValueError("incomplete proof")

if __name__=="__main__":
    proofs=json.loads(PATH.read_text())
    for label,data in cases.items():
        print(label,verify(data,proofs[label]))
    print("PASS: all deletion witnesses")
