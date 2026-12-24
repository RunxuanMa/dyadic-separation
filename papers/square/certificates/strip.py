"""Exact verification of the full second six-point score branch."""
from itertools import combinations
from math import isqrt
from pathlib import Path
import json
from check import need, starts, divide, contract, fits, UNIT

# Lengths, row coefficients and parameters are all in units 1/UNIT here.
H = UNIT//2
END = 226*UNIT//1000
RAD = UNIT//200
K = 10_000
QMAX = 907
MARGIN = UNIT//10_000
PATH = Path(__file__).with_name('strip.json')
IJ = tuple(combinations(range(6),2))
C = ((0,0),(UNIT,0),(0,UNIT),(UNIT,UNIT))

def reference(h):
    return C+((H,h),(H,UNIT-h))

def min2(h):
    return H**2+h**2

def lower(h):
    p = reference(h)
    return sum(isqrt(sum((x-y)**2 for x,y in zip(p[i],p[j]))) for i,j in IJ)

def targets(l,h):
    return [[(max(x,y)-RAD,min(x,y)+RAD) for x,y in zip(p,q)]
            for p,q in zip(reference(l),reference(h))]

def upper(b,score):
    """Anchor majorization and coordinate-wise score contraction."""
    a=[h if l+h>=UNIT else l for l,h in b]
    caps=[]
    total=0
    for i in range(0,12,2):
        def major(x,y):
            u,v=2*x-a[i],2*y-a[i+1]
            return sum(isqrt((u-a[j])**2+(v-a[j+1])**2)+1
                       for j in range(0,12,2) if i!=j)
        A,B,C,D=[major(x,y) for x in b[i] for y in b[i+1]]
        M=max(A,B,C,D)
        total+=M
        caps.extend([(M-max(A,B),M-max(C,D)),(M-max(A,C),M-max(B,D))])
    slack=total-2*score
    if slack<0:return False
    for i,(p,q) in enumerate(caps):
        l,h=b[i]
        if p>slack:b[i]=(h-(slack*(h-l)+p-1)//p,h)
        if q>slack:b[i]=(l,l+(slack*(h-l)+q-1)//q)
    return True

def shrink(b,l,h):
    score=lower(h)-MARGIN
    for _ in range(5):
        old=b.copy()
        if not contract(b,min2(l)):return "!"
        if not upper(b,score):return "-"
        if old==b:break
    return ""

def cut(b,l,h,q):
    if q==12:
        v=(l+h)//2
        need(l<v<h)
        return (b.copy(),l,v),(b.copy(),v,h)
    u,v=divide(b,q)
    return (u,l,h),(v,l,h)

def replay(b,l,h,node,counts):
    why=shrink(b,l,h)
    if why:
        need(node==why)
        counts[0 if why=="!" else 1]+=1
        return
    need(type(node) is list and len(node)>0)
    if node[0]=="fit":
        _,g,*js=node
        need(type(g) is int and 0<=g<8)
        need(len(js)==6 and len(set(js))==6)
        for j,w in zip(js,targets(l,h)):
            need(type(j) is int and 0<=j<6)
            need(fits(b,j,g,w))
        counts[2]+=1
        return
    q,a,c=node
    u,v=cut(b,l,h,q)
    counts[3 if q==12 else 4]+=1
    replay(*u,a,counts)
    replay(*v,c,counts)

def local_rows(l,h):
    """Enclose each row of the augmented comparison system on the whole slab."""
    rows=[]
    def add(row1,row2,cost=0):
        rows.append(([(min(x,y),max(x,y)) for x,y in zip(row1,row2)],cost))
    for i in range(8):
        row=[0]*12
        row[i]=UNIT if C[i//2][i%2] else -UNIT
        add(row,row)
    for i,j in ((0,4),(1,4),(2,5),(3,5)):
        def contact(z):
            p=reference(z)
            row=[0]*12
            for k in (0,1):
                row[2*i+k]=p[j][k]-p[i][k]
                row[2*j+k]=-row[2*i+k]
            return row
        add(contact(l),contact(h),4)
    # Derived normal inequalities at both opposite edges.
    for i,j,k,s in ((1,3,9,-1),(5,7,11,1)):
        row=[0]*12
        row[i]=row[j]=s*(3*UNIT//4)
        row[k]=s*UNIT
        add(row,row)
    # Exact outward interval for the three gradient magnitudes A,B,C.
    def norm(z):
        return isqrt(H*H+z*z)
    def inv(z):
        return H*UNIT//(norm(z)+1), H*UNIT//norm(z)+1
    def ratio(z):
        return z*UNIT//(norm(z)+1), z*UNIT//norm(z)+1
    def grad(a,b):
        # lower/upper are formed termwise by monotonicity.
        inv2=isqrt(UNIT**2//2)
        j=0 if a==l else 1
        return (UNIT+inv2+j+inv(b)[j]+inv(UNIT-a)[j],
                UNIT+inv2+j+ratio(a)[j]+ratio(UNIT-b)[j],
                UNIT+2*ratio(UNIT-b)[j]-2*ratio(b)[1-j])
    def signed(a,b):
        x,y,z=grad(a,b)
        return [x,y,-x,y,x,-y,-x,-y,0,z,0,-z]
    add(signed(l,h),signed(h,l),72)
    return rows

def bound(rows,j,s,w):
    r=[[0,0] for _ in range(12)]
    r[j]=[-s*K*UNIT,-s*K*UNIT]
    cost=0
    for i,k in w:
        need(type(i) is int and 0<=i<len(rows))
        need(type(k) is int and k>=0)
        row,charge=rows[i]
        for a,(x,y) in zip(r,row):
            a[0]+=x*k
            a[1]+=y*k
        cost+=k*charge
    d=sum(max(-x,y) for x,y in r)+RAD*cost
    need(d<K*UNIT, "insufficient contraction")
    return (1000*d+K*UNIT-1)//(K*UNIT)

def verify(cert):
    need(UNIT%30000==0 and END+RAD<H and H*2==UNIT)
    need(200*RAD==UNIT and 10000*MARGIN==UNIT)
    # t <= .55 and t + sqrt(t^2 - RAD^2) >= .99.
    need((H*H+END*END)*10_000<=55**2*UNIT**2)
    need(H**2-RAD**2>=(49*UNIT//100)**2)
    need(55*16<=99*9)  # the coefficient 3/4 in the derived normal rows
    # END encloses h at t=(sqrt(7)-1)/3.
    need(UNIT-2*END>=H and 2*(UNIT//3)**2<min2(0))
    need(36*(UNIT//2-END)**2 + 12*(UNIT//2-END)*UNIT <= 6*UNIT**2)
    left=0
    worst=0
    for right,dual in cert['slabs']:
        need(type(right) is int and left<right<=END and len(dual)==24)
        rows=local_rows(left,right)
        worst=max(worst,*(bound(rows,i//2,1-2*(i%2),w) for i,w in enumerate(dual)))
        left=right
    need(left==END and worst<=QMAX)
    # The negative gradient row has quadratic cost 72. The
    # resulting score deficit is at least .036 times M.
    need(1000*72*RAD*(1000-QMAX)>=36*QMAX*UNIT)
    need(MARGIN*1000<=36*UNIT)
    trees=cert['cover']
    roots=list(starts(6))
    need(len(roots)==len(trees))
    counts=[0]*5
    for b,tree in zip(roots,trees):
        replay(b,0,END,tree,counts)
    need(sum(counts[:3])==len(roots)+sum(counts[3:]))
    return [len(cert['slabs']),worst,len(roots)]+counts

if __name__=="__main__":
    print("slabs  permille  roots  spacing  score  fit  h-cuts  coordinate-cuts")
    print(*verify(json.loads(PATH.read_text())),sep="  ")
    print("PASS")
