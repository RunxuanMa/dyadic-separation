"""Exact interval checks for twelve points from s7 to sqrt(34)/15.
Run with CPython 3.10+ (standard library). Floating point helps guess
centres for scalar equations, and is NEVER used to accept a test.
Numbers in the proof are scaled integers with outward rounding.
For the indexing convention see the tail section in TwelveSites.tex.
The parameter labels s_7,...,s_11 are those of the twelve-site paper.
"""
from math import isqrt, sqrt
from fractions import Fraction

L=1 << 136
def check(v):
    if not v: raise ValueError("inconclusive enclosure")
class I:
    __slots__='a','b'
    def __init__(self,a,b):
        self.a=a; self.b=b
    def __repr__(self):
        def show(n):
            a,b=divmod(abs(n),10**11)
            return ('-' if n<0 else '')+str(a)+'.'+str(b).zfill(11)
        return '['+show(self.a*10**11//L)+', '+show(-(-self.b*10**11//L))+']'
    def __neg__(s):return I(-s.b,-s.a)
    def __add__(s,t):
        if isinstance(t,J):return NotImplemented
        if type(t)==int:return I(s.a+t*L,s.b+t*L)
        return I(s.a+t.a,s.b+t.b)
    __radd__=__add__
    def __sub__(s,t):return s+-t
    def __rsub__(s,t):return -s+t
    def __mul__(s,t):
        if isinstance(t,J):return NotImplemented
        if type(t)==int:return I(t*s.a,t*s.b) if t>=0 else I(t*s.b,t*s.a)
        p=s.a*t.a,s.a*t.b,s.b*t.a,s.b*t.b
        return I(min(p)//L,-(-max(p)//L))
    __rmul__=__mul__
    def inv(s):
        check(s.a*s.b>0)
        return I(L**2//s.b,-(-L**2//s.a))
    def __truediv__(s,t):
        if type(t)==int and t>0:return I(s.a//t,-(-s.b//t))
        return s*t.inv()
    def __rtruediv__(s,t):return t*s.inv()
    def root(s):
        check(s.a>=0)
        return I(isqrt(s.a*L),isqrt(s.b*L)+1)
    def mid(s):
        m=(s.a+s.b)//2
        return I(m,m)
    def hull(s,t):return I(min(s.a,t.a),max(s.b,t.b))
    def meet(s,t):
        a=max(s.a,t.a);b=min(s.b,t.b)
        check(a<=b)
        return I(a,b)
def i(x):
    if isinstance(x,I):return x
    if type(x)==int:return I(x*L,x*L)
    x=Fraction(x)*L
    return I(x.numerator//x.denominator,-(-x.numerator//x.denominator))
def rng(a,b):return I(i(a).a,i(b).b)
Z=i(0)
# Coefficients through degree two (half the ordinary second derivative).
class J:
    __slots__='v','d','e'
    def __init__(s,v,d=Z,e=Z):s.v=i(v);s.d=i(d);s.e=i(e)
    def __repr__(s):return str((s.v,s.d,s.e))
    def __neg__(s):return J(-s.v,-s.d,-s.e)
    def __add__(s,t):
        if type(t)!=J:return J(s.v+t,s.d,s.e)
        return J(s.v+t.v,s.d+t.d,s.e+t.e)
    __radd__=__add__
    def __sub__(s,t):return s+-t
    def __rsub__(s,t):return -s+t
    def __mul__(s,t):
        if type(t)!=J:return J(s.v*t,s.d*t,s.e*t)
        return J(s.v*t.v,s.d*t.v+s.v*t.d,s.e*t.v+s.d*t.d+s.v*t.e)
    __rmul__=__mul__
    def inv(s):
        v=s.v.inv(); d=-s.d*v*v
        return J(v,d,-v*(s.e*v+s.d*d))
    def __truediv__(s,t):
        if type(t)==int and t>0:return J(s.v/t,s.d/t,s.e/t)
        return s*t.inv()
    def __rtruediv__(s,t):return t*s.inv()
    def root(s):
        v=s.v.root(); d=s.d/(2*v)
        return J(v,d,(s.e-d*d)/(2*v))
def sq(x):return x*x
def rt(x):return sqrt(x) if type(x)==float else x.root()
R=i(3).root();C=rt(80-24*R)/16;T=rt(i(34))/15
def D(t,x):return rt(sq(t)-sq(1-2*rt(sq(t)-sq(x))))
def F(t,x,k):
    r=sqrt(3) if type(x)==float else R
    y=rt(sq(t)-sq(x)); b=1-2*x; w=1-2*y
    if k==1:return sq((b-D(t,x))/2)+sq((1-b/r)/2)-sq(t)
    if k==3:return sq(1-4*x)+sq(w)-sq(t)
    if k==4:return b-r*w
    check(k==0)
    p=(x+r*y)/2
    return sq(b-p)+sq(1-r*p)-sq(t)
def stable(t):
    y=(1-t)/2
    return F(t,rt(t*t-y*y),0)
def guess(v,k):
    # guesses affect speed only
    x=(.22,.2,0,.2,.204)[k]
    for _ in range(15):
        g=F(v,x,k);x-=g*1e-7/(F(v,x+1e-7,k)-g)
        if abs(g)<1e-14:break
    return int(x*L)
# Construct a verified interval Newton tube, including the graph derivatives.
# Existence is certified by interval endpoint signs and uniqueness by F_x.
def zero(t,k):
    region=limits[k];check(region.a<=t.v.a and t.v.b<=region.b)
    a=guess(t.v.mid().a/L,k)
    h=max((t.v.b-t.v.a)*9,L//10**12)
    x=I(a-h,a+h)
    dx=F(t.v,J(x,1),k).d
    sign=1 if dx.a>0 else -1
    check((sign*dx).a>0)
    # Interval Newton inclusion: throughout the box M-F(M)/F_x lies
    # strictly inside. The mean-value theorem then brackets a unique zero.
    center=I(a,a)
    b=center-F(t.v,center,k)/dx
    check(x.a<b.a and b.b<x.b)
    x=b
    for _ in range(2):
        dx=F(t.v,J(x.hull(center),1),k).d
        x=x.meet(center-F(t.v,center,k)/dx)
    dx=F(t.v,J(x,1),k).d
    v=-F(t,x,k).d/dx
    e=-F(t,J(x,v),k).e/dx
    w=windows[k];check(w.a+1<x.a and x.b<w.b-1)
    return J(x,v,e)
def branch(v,k,quiet=False,extra=False):
    t=J(v,1);r=R
    y=lambda x:rt(t*t-x*x)
    b=lambda x:1-2*x
    w=lambda x:b(y(x))
    d=lambda x:y(w(x))
    p=lambda x:(x+r*y(x))/2
    q=lambda x:(b(x)-d(x))/2
    gh=lambda x:(p(x),1-r*p(x))
    gj=lambda x:(d(x)+x,y(x))
    hj=lambda x:((d(x)+r*w(x))/2,(w(x)+r*d(x))/2)
    if k!=2:u=zero(t,k)
    if k==0:
        x=z=u;U=V=gh(u)
    elif k==1:
        z=u;x=q(z);U=gj(z);V=hj(x)
    elif k==2:
        z=(2*r+5*rt(28*t*t-4))/28
        x=q(z);U=gj(z)
        check((r*y(z)-z).v.a>0 and (2-r*z).v.a>0)
        l=rt(t*t/(sq(b(z))+sq(w(x)))-i('1/4'))
        V=(b(z)/2+l*w(x),w(x)/2+l*b(z))
    elif k in (3,4):
        x=z=u;U=V=(gj(u) if k==3 else hj(u))
    else:
        raise RuntimeError('unknown branch')
    def side(x,u,v):
        l=t*t-sq(w(v))
        if k==0 and extra:return l
        if k==0 and quiet:
            check(l.v.b>=0)
            f=J(I(max(0,l.v.a),l.v.b).root())
        else:f=rt(l)
        return [(f,J(0)),(b(x),J(0)),u,(J(1),J(0)),(J(1),2*y(x)),(1-x,y(x))]
    if k==0 and extra:return side(x,U,z)
    return side(x,U,z)+[(1-a,1-bb) for a,bb in side(z,V,x)]
def euclid2(P,Q):return sq(P[0]-Q[0])+sq(P[1]-Q[1])
pairs=[(a,b) for a in range(12) for b in range(a+1,12)]
def score(P):return sum(rt(euclid2(P[a],P[b])) for a,b in pairs)
names=['GH/GH','GJ/HJ','GHJ/H','GJ/GJ','HJ/HJ']
def edges(k):
    z=set()
    for j,m in enumerate(names[k].split('/')):
        add=lambda a,b:z.add(tuple(sorted(((a+6*j)%12,(b+6*j)%12))))
        for a,b in [(0,10),(1,2),(1,5),(3,5),(4,5)]:add(a,b)
        for ch in m:add(2,dict(G=11,H=10,J=0)[ch])
    return z
def residual(P,v,a,b):return euclid2(P[a],P[b])-sq(J(v,1))
def cover(name,a,b,fn,limit=60):
    stack=[rng(a,b)];counter=0
    while stack:
        v=stack.pop()
        try:fn(v)
        except (ValueError,ZeroDivisionError):
            if v.b-v.a<L>>limit:
                print('FAIL',name,v,flush=True); raise
            m=v.mid().a;stack.extend((I(m,v.b),I(v.a,m)));continue
        counter+=1
    print(name,counter,'cells',flush=True)
def isolate(f,a,b,n=75):
    l=i(a);u=i(b)
    sig=1 if f(l).b<0 else -1
    check((f(l)*sig).b<0 and (f(u)*sig).a>0)
    for j in range(n):
        m=rng(l,u).mid()
        if (f(m)*sig).b<0:l=m
        elif (f(m)*sig).a>0:u=m
        else:break
    return rng(l,u)
def root_box(a):
    return str((a.a*10**20)//L),str(-(-a.b*10**20//L))
windows={0:rng('.19','.23'),1:rng('.18','.21'),3:rng('.19','.21'),4:rng('.19','.21')}
limits={0:rng('.38206939','.388731'),1:rng('.3848','.388731'),
        3:rng('.3873','.388731'),4:rng('.38206939','.388731')}
def uniqueness():
    for k in windows:
        stack=[(limits[k],windows[k])]; count=0
        while stack:
            a,b=stack.pop()
            try:
                s=F(a,J(b,1),k).d
                check(s.a>0 if k==1 else s.b<0)
            except ValueError:
                check(max(a.b-a.a,b.b-b.a)>L//10**8)
                if a.b-a.a>b.b-b.a:
                    c=a.mid();stack.extend(((I(a.a,c.a),b),(I(c.a,a.b),b)))
                else:
                    c=b.mid();stack.extend(((a,I(b.a,c.a)),(a,I(c.a,b.b))))
                continue
            count+=1
        print('unique root if present',k,count,flush=True)
ce=edges(0)|edges(3)|edges(4)
def feasible(v,k):
    if k==0:
        l=branch(v,0,extra=True);check(l.d.a>0)
    P=branch(v,k,quiet=(k==0))
    for n,(x,y) in enumerate(P):
        for j,w in enumerate((x,y)):
            index=2*n+j
            if index in (1,3,6,7,8,13,15,18,19,20):continue
            if k==0 and index in (0,12):
                check(w.v.b<L//2 if index==0 else w.v.a>L//2);continue
            check(0<w.v.a and w.v.b<L)
    E=edges(k)
    for a,b in pairs:
        if (a,b) in E:continue
        q=residual(P,v,a,b)
        if q.v.a>0:continue
        # If the slack has a known exact endpoint zero, use a strict
        # derivative bound over the whole interval up to that endpoint.
        if (a,b)==(2,8) and k==3:
            V=v.hull(T)
            check(residual(branch(V,k),V,a,b).d.b<0)
        elif (a,b) in ce:
            V=v.hull(C)
            check((residual(branch(V,k),V,a,b).d*(1 if k==3 else -1)).a>0)
        else:check(False)
def convex(v):
    s=[score(branch(v,k)) for k in [0,1,2,4]]
    for u,w in zip(s,s[1:]):check((u.e-w.e).a>0)
def quick0(v):
    P=branch(v,0,quiet=True)
    Q=branch(v,4)
    # Near the singular lower end use values, not derivatives.
    check((score(P).v-score(Q).v).a>0)
def limits_at_kinks(s):
    p=branch(s,0,quiet=True)
    # Only A_0 and A_1 have a displacement of square-root order at s_7.
    # Differentiate their score along opposite horizontal unit velocities.
    q=[(J(x.v,1 if j==0 else -1 if j==6 else 0),J(y.v))
       for j,(x,y) in enumerate(p)]
    loss=-score(q).d*rt(branch(s,0,extra=True).d)
    print('s7 loss coefficient',loss)
    check(loss.a>0)
    for k in [4,3]:
        print('s11 one-sided derivative, k=',k,score(branch(C,k)).d)
    check((score(branch(C,4)).d-score(branch(C,3)).d).a>0)
    # The two solutions of the H intersection differ by the sign of
    # its square root. At each join the required root has positive sign.
    for v in (s,C):
        P=branch(v,0,quiet=True)
        check((P[2][0]-P[1][0]/2).v.a>0)
        check((P[2][1]-P[10][1]/2).v.a>0)

def run():
    uniqueness()
    s=isolate(stable,'.38206','.38208')
    check(stable(J(rng('.38206','.38208'),1)).d.b<0)
    print('root endpoints in units of 10^(-20)')
    print('s7',root_box(s),'s11',root_box(C),'T',root_box(T),flush=True)
    start=rt(s*s-sq((1-s)/2))
    check(i('.22').b<start.a<start.b<i('.225').a)
    limits_at_kinks(s)
    for k,l,u in [(0,s,C),(1,'.3852',C),(2,'.385',C),(4,s,C),(3,C,T)]:
        cover('feasible '+str(k),l,u,lambda v:feasible(v,k))
    cover('0 > 4',s,'.3848',quick0)
    # Outside the crossing brackets the sign of each difference follows
    # from strict convexity and its second zero at C.
    for a,b,l,u in [(0,1,'.3856','.3857'),(1,2,'.3858','.3859'),(2,4,'.3874','.38743')]:
        def gap(v):return score(branch(v,a)).v-score(branch(v,b)).v
        check(gap(i(l)).a>0 and gap(i(u)).b<0)
        root=isolate(gap,l,u)
        da=score(branch(root,a)).d
        db=score(branch(root,b)).d
        check((da-db).b<0)
        print('crossing',a,b,root_box(root),'slopes',da,db,flush=True)
    cover('strict convexity','.3848',C,convex)
    print('All tail checks passed.')

if __name__=='__main__':run()
