"""Exact integer checks for GenericPhase.md. Run with Python 3.10 or later."""
from math import isqrt

S = 10**10
CUT = 145*S//100
S3 = isqrt(3*S*S)
R3 = S3+1


def short_test(lo, hi, first):
    # Multiply both sides of the derivative test by s*h. The angular
    # terms below are h times the indicated directional derivative.
    a,b,c = lo
    A,B,C = hi
    aa,bb,cc = a*a,b*b,c*c
    AA,BB,CC = A*A,B*B,C*C
    h = isqrt(min(4*i*j-(i+j-k)**2 for i in (aa,AA)
                   for j in (bb,BB) for k in (cc,CC)))
    H = isqrt(4*AA*BB-max(0,aa+bb-CC,cc-AA-BB)**2)+1
    def ratio(x,y,z,t):
        return (x//(y if x<0 else t), -((-z)//(y if z>0 else t)))
    def angles(x,X,y,Y,z,Z,d,e,f):
        u,v = ratio(
            z*z-X*X-Y*Y,y,Z*Z-x*x-y*y,Y)
        w,r = ratio(y*y-X*X-Z*Z,z,Y*Y-x*x-z*z,Z)
        return (2*d*x+e*u+f*w,2*d*X+e*v+f*r)
    def delta(x,X):
        return h//(isqrt(4*S*S-x*x)+1), -(-H//isqrt(4*S*S-X*X))
    def add(i,j):
        return i[0]+j[0],i[1]+j[1]
    def sub(i,j):
        return i[0]-j[1],i[1]-j[0]
    def span(i):
        return max(abs(i[0]),abs(i[1]))
    u = angles(a,A,b,B,c,C,first,1,1)
    v = angles(b,B,c,C,a,A,1,1,first)
    w = angles(c,C,a,A,b,B,1,first,1)
    x = delta(a,A) if first else (0,0)
    y,z = delta(b,B), delta(c,C)
    def term(x,X,y,z):
        return min(x*(y+z-x*x),X*(y+z-X*X))
    D = 2*(first*term(a,A,bb,cc)+term(b,B,aa,cc)+term(c,C,aa,bb))
    # One row for each unit vector attaining the maximum on the face.
    W = [sub(w,add(x,y)),add(w,sub(x,y)),sub(w,add(x,y)),add(w,sub(y,x)),
         add(v,sub(z,x)), add(u,sub(z,y))]
    V = [add(v,add(x,z)),add(v,sub(z,x)),add(u,add(y,z)),add(u,sub(z,y)),
         add(u,sub(y,z)),add(v,sub(x,z))]
    for i,(t,r) in enumerate(zip(W,V)):
        if (span(t)+span(r))*S*S >= D:
            if not first and C<=101*S//100 and i in (3,4) and t[0]>0 and r[1]<0:
                continue
            return False
    return True


def search(lo,hi,test,arg,limit=55):
    todo = [(lo,hi,0)]
    count = depth = 0
    while todo:
        low,high,d = todo.pop()
        count += 1
        depth = max(depth,d)
        a,b,c = low
        A,B,C = high
        low = a,max(a,b),max(a,b,c)
        high = min(A,B,C),min(B,C),C
        if any(x>y for x,y in zip(low,high)) or test(low,high,arg):
            continue
        assert d<limit, (low,high)
        i = max(range(3), key=lambda i: high[i]-low[i])
        m = (high[i]+low[i])//2
        todo += [(low,high[:i]+(m,)+high[i+1:],d+1),
                 (low[:i]+(m,)+low[i+1:],high,d+1)]
    print(test.__name__,arg,count,depth,flush=True)


M = -(2*S*S//-S3)-S

def neg(x):
    return -x[1],-x[0]

def add(x,y):
    return x[0]+y[0],x[1]+y[1]

def prod(x,y):
    p,q,r,t=x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]
    return min(p,q,r,t),max(p,q,r,t)

def cmul(x,y):
    a,b=x
    c,d=y
    return add(prod(a,c),neg(prod(b,d))),add(prod(a,d),prod(b,c))


def long_test(lo,hi,k):
    # The last k sides carry the 1/4 cotangent charge.
    a,b,c = lo
    A,B,C = hi
    aa,bb,cc = a*a,b*b,c*c
    AA,BB,CC = A*A,B*B,C*C
    HH = 4*AA*BB-max(0,aa+bb-CC,cc-AA-BB)**2
    if HH*S*S < aa*bb*cc:
        return True
    h = isqrt(max(aa*bb*cc//(S*S),3*S**4,
        min(4*i*j-(i+j-m)**2 for i in (aa,AA)
                   for j in (bb,BB) for m in (cc,CC))))
    H = isqrt(HH)+1
    # Numerators for exp(i A), exp(i B), exp(i C), at scale S**2.
    angles = [((bb+cc-AA,BB+CC-aa),(h,H)),
              ((cc+aa-BB,CC+AA-bb),(h,H)),
              ((aa+bb-CC,AA+BB-cc),(h,H))]
    cot = sum(t[0][1] for t in angles[-k:])
    R = h//R3-S+(cot*S//(-4*(h if cot>0 else H)))
    if R <= 0:
        return False
    roots = [isqrt(4*S*S-l*l) for l in hi]
    G,L = [],[]
    for l,r,t in zip(lo,hi,roots):
        f = -(-2*S*r//S3)
        L.append(max(S,min(f,-(-(r*r-l*t*S//R3)//S))))
        a0 = (l+t*S//R3)//2-S
        a1 = max(l*S//R3,(t+l*S//R3)//2)-S
        G.append(-(-f*(M-max(0,min(a0,a1)))//S))
    if sum(G)-min(G)<R:
        return True
    # The unit complex numbers for x,y,z can be rotated by -pi/3.
    # Numerators below are at scale 2*S.
    p = [((l,r),(-(isqrt(4*S*S-l*l)+1),-t)) for l,r,t in zip(lo,hi,roots)]
    n = [(xx,neg(yy)) for xx,yy in p]
    def bound(i,sg1,sg2):
        j = (i+1)%3
        m = (i+2)%3
        z = cmul(angles[i],cmul((p if sg1>0 else n)[j],(p if sg2>0 else n)[m]))
        den = 8*lo[j]*lo[m]*S*S
        u,v = [max(-x,y) for x,y in z]
        return min(M,-(-max(u*S3+v*S,2*v*S)*S//(den*S3))-S)
    def w(i,x):
        return min(G[i],-(-L[i]*x//S))
    cm = bound(2,-1,-1)
    bp = bound(1,1,1)
    ap = bound(0,1,1)
    if max(w(1,cm)+w(2,bp),w(0,cm)+w(2,ap))>=R:
        return False
    ca = bound(2,1,-1)
    cb = bound(2,-1,1)
    bz = bound(1,1,-1)
    az = bound(0,-1,1)
    return max(w(1,ca)+w(2,bz),w(0,cb)+w(2,az),
               w(0,bz)+w(1,bound(0,1,-1)),w(1,az)+w(0,bound(1,-1,1)))<R


if __name__ == '__main__':
    for first in [0,1]:
        search((S,)*3,(CUT if first else S,CUT,CUT),short_test,first)
    for k in range(1,4):
        search((S,)*(3-k)+(CUT,)*k,(CUT,)*(3-k)+(2*S,)*k,long_test,k)
