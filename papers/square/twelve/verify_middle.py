"""Twelve points in the square, branches III--VII.
Run with python3 verify_middle.py (standard library, no input).
All enclosures use integers with 136 binary fractional digits.
A displayed decimal approximation has no role in the acceptance tests.
The paper gives the coordinate convention and reduction to the tested cases.
"""
from math import isqrt
from fractions import Fraction


L=1 << 136
def check(v):
    if not v: raise ValueError("inconclusive enclosure")
class I:
    __slots__='a','b'
    def __init__(self,a,b):
        self.a=a; self.b=b
    def __repr__(self):return '[%.14g, %.14g]'%(self.a/L,self.b/L)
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
    def mag(s):return max(abs(s.a),abs(s.b))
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
Z=i(0);O=i(1)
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
def rt(x):return x.root()
R=rt(i(3)); L0=R+1; T0=1/L0
def norm(d):
    return rt(d[0]*d[0]+d[1]*d[1])
def sub(p,q):return p[0]-q[0],p[1]-q[1]
def dot(p,q):return p[0]*q[0]+p[1]*q[1]
def rot(p,k,l=Z):
    a,b=p
    for _ in range(k):a,b=l-b,a
    return a,b
def val(x):return x.v if type(x)==J else x
def ref():
    return [rot(p,j,L0) for j in range(4) for p in [(Z,Z),(R/2,O/2),(R,Z)]]
X0=ref()
def grad(X,j):
    x,y=Z,Z
    for k,p in enumerate(X):
        if k!=j:
            d=sub(X[j],p)
            h=norm(d)
            x+=d[0]/h;y+=d[1]/h
    return x,y
def boxcheck():
    # 0.025 in original units, relative to the critical points.
    b=i('0.025')
    X=[(x*T0,y*T0)for x,y in X0]
    t=T0+rng('-.0002','.0002')
    active=BASE|{(3,4),(0,11),(9,10),(5,6)}
    for j,p in enumerate(X):
        for k,q in enumerate(X[:j]):
            if (k,j) not in active:
                check((norm(sub(p,q))-3*b-t).a>0)
    # Positive score derivative at all possible locations by normalized-vector estimates
    # ||u-u0|| <= 2 sin(asin(2 sqrt(2)b/d0)/2).
    for j,v in [(0,(-O,Z)),(0,(Z,-O)),(1,(i('.90'),-O)),(2,(-i('.10'),-O))]:
        err=Z
        for k in range(12):
            if k!=j:err+=rt(2-2*rt(1-8*b*b/dot(sub(X[j],X[k]),sub(X[j],X[k]))))
        val0=dot(grad(X,j),v)-norm(v)*err
        check(val0.a>0)
    # contact-preserving inequalities for U and V
    check((i('.9')*(R*T0/2-2*b)-T0/2-b).a>0)
    check((T0/2-2*b-i('.1')*(R*T0/2+2*b)).a>0)
    check((i('.1')*(T0-2*b)-b).a>0)
    check(((R*T0-b)/t-i('1.65')).a>0)
    check(((R*T0+b)/t-i('1.82')).b<0)
    check(((T0-b)/t-i('.92')).a>0)
    check(((T0+b)/t-i('1.08')).b<0)
    check((i('1.08')/rt(4-sq(i('1.08')))).b<i('.65').a)
    print('Critical neighbourhood, elementary directional tests passed.')
def nextq(q,e,sig):
    d=e*e
    if val(q).b<0:return -sig-R*q
    check(val(q).a>=0)
    return -sig+q*(2+d*q)/(R+rt(3-2*d*q-d*d*q*q))
def prevq(q,e,sig,pos):
    if not pos:return -(q+sig)/R
    d=e*e; b=q+sig
    return b*(2*R-d*b)/(1+rt(1+d*b*(2*R-d*b)))
def offset(e,P,Q,sig,mode):
    # scaled displacements of O,U,V relative to X0. P = q[i-1], Q=q[i].
    d=e*e; s=1+d*P; v=R-d*(sig+Q)
    C=rt(-P*(1+s)) if val(P).b<0 else Z
    A=sig+Q
    if mode=='T': # triple
        dx,dy=(C-e*A)/2,(e*P+R*C)/2
    elif mode=='A': # contact corner and V
        y=rt(1-sq(v-e*C)/4)
        dx,dy=(C-e*A)/2,(e*A+C)*(R+v-e*C)/(4*(y+O/2))
    elif mode=='D':
        b=(2*R*A-2*P-d*(A*A+P*P))/(4*(s*s+v*v))
        if type(b)==I: b=I(max(b.a,0),max(b.b,0))
        l=rt(b)
        dx,dy=-e*A/2+s*l,e*P/2+v*l
    return [(C,Z),(dx,dy),(-e*A,Z)]
def deltaX(e,Q,sig,mode):
    return [rot(p,k,-sig*e) for k,m in enumerate(mode)
            for p in offset(e,Q[k-1],Q[k],sig,m)]
def scaled(e,Q,sig,mode):
    # Rationalized score (S(X)-S(X0))/e in unit-clearance coordinates.
    shifts=deltaX(e,Q,sig,mode)
    z=Z
    for k in range(12):
        for j in range(k):
            x=sub(X0[k],X0[j]);v=sub(shifts[k],shifts[j])
            p=(x[0]+e*v[0],x[1]+e*v[1])
            z+=(2*dot(v,x)+e*dot(v,v))/(norm(x)+norm(p))
    return z
def base_q(e,four):
    q=[Z]*4
    q[3]=prevq(Z,e,1,True)
    if four:
        q[2]=prevq(q[3],e,1,True)
        q[1]=prevq(q[2],e,1,True)
    else:q[1]=q[3]
    return q
def lead(e,four=False):
    return scaled(e,base_q(e,four),1,'TDTT' if four else 'TDTD')
def acyclic(e):
    # Side index zero is anchored.  The choices of the other
    # anchors / active edge to left / active edge to right are
    # implemented by choosing a cut on every arc between anchors.
    from itertools import product
    sig=1
    for mask in product((False,True),repeat=3):
        anchors=[0]+[j+1 for j in range(3) if mask[j]]+[4]
        lengths=[b-a for a,b in zip(anchors,anchors[1:])]
        for cuts in product(*(range(w) for w in lengths)):
            starts=[a+j for a,j in zip(anchors,cuts)]
            free=sum(w-j-1 for w,j in zip(lengths,cuts))
            for signs in product((True,False),repeat=free):
                choose=iter(signs)
                Q=[Z]*5
                modes=['T']*4
                ok=True
                for a,b,k in zip(anchors,anchors[1:],starts):
                    for j in range(a+1,k+1):
                        q=nextq(Q[j-1],e,sig)
                        check(q.a*q.b>0)
                        Q[j]=q
                    for j in range(b-1,k,-1):
                        pos=next(choose)
                        q=prevq(Q[j+1],e,sig,pos)
                        check(q.a*q.b>0)
                        if (q.a>0)!=pos:ok=False;break
                        Q[j]=q
                    if not ok:break
                    margin=Q[k+1]-nextq(Q[k],e,sig)
                    if margin.a>0:modes[(k+1)%4]='D'
                    elif margin.b<0:modes[(k+1)%4]='A'
                    else:modes[(k+1)%4]='?'
                if ok:
                    key=''.join(('0' if p.a==p.b==0 else ('+' if p.a>0 else '-')) for p in Q[:4])
                    if (key=='0+++' and ''.join(modes)=='TDTT') or (key=='0+0+' and ''.join(modes)=='TDTD'):continue
                    for m in product(*( ('A','D') if s=='?' else (s,) for s in modes)):
                        yield Q[:4],''.join(m),key
def full_cycle(e):
    # q_i >= -1, q_i <= r-1 in the all-triples case (right side).
    # Exact first-order term and second-order Lipschitz bound on the score.
    d=e*e
    C=rt(i(2))
    speed=[C+2*e,C+4*e,(R+2)*e]
    c=-(grad(X0,0)[0]+dot(grad(X0,1),(O/2,R/2)))
    check(c.a>0)
    first= -c*rt(2-d)*4/(1+R)
    # use exact first derivative for the remaining e-scaled terms
    for j in range(4):
        for k,(dx,dy) in enumerate([(Z,Z),(-rng(0,R)/2,rng(-1,1)/2),(-rng(0,R),Z)]):
            first+=e*dot(grad(X0,3*j+k),rot((dx,dy),j,-O))
    # Pairwise norm bounded above by tangent plus ||change||^2/(2d0).
    # tighter: sum ||vi-vj||² <= n sum ||vi||²
    upper=first+e*24*sum(s*s for s in speed)
    return upper
def local():
    boxcheck()
    full=rng(0,'.039')
    check((1/(T0-i('.0002'))-L0).b<sq(i('.039')).a)
    check((L0-1/(T0+i('.0002'))).b<sq(i('.039')).a)
    # left side. Every H outputs s_i>1, so an anchored path
    # proceeds only forwards. The closed cycle has all q_i>0 too.
    # q <= 1/(1-.65) < 3.  All U's touch the corner.
    s=rng(1,1+3*sq(full));v=L0+sq(full)-s
    y=rt(1-sq(v)/4)
    X=[rot(p,j,L0+sq(full)) for j in range(4) for p in [(Z,Z),(v/2,y),(v,Z)]]
    check((dot(grad(X,1),(-O/2,v/(4*y)))-grad(X,2)[0]).b<0)
    # right side
    eps=J(Z,O)
    slope=lead(eps,True)-lead(eps)
    check(slope.d.a>i('-26.03').b and slope.d.b<i('-26.02').a)
    check(lead(eps).v.a>i('-16.021').b and lead(eps).v.b<i('-16.020').a)
    pending=[full];n=0
    while pending:
        e=pending.pop();n+=1
        base=lead(e)
        tests=[]
        if e.a==0:
            eps=J(e,O)
            tests.append((lead(eps,True)-lead(eps)).d)
        else:tests.append(lead(e,True)-base)
        tests.append(full_cycle(e)-base)
        worst=None
        for Q,m,key in acyclic(e):
            gap=scaled(e,Q,1,m)-base
            tests.append(gap)
            if worst is None or gap.b>worst[0].b:worst=gap,m,key,Q
        if max(a.b for a in tests)>=0:
            if e.b-e.a<L//100000:
                print('FAIL',e,tests[0],tests[1],worst);check(False)
            pending.extend([I(e.a,e.mid().a),I(e.mid().a,e.b)])
    print('Checked all local candidates on both sides in',n,'nodes')
def dst(P,j,k):return norm(sub(P[j],P[k]))
def score(P):return sum(dst(P,j,k) for j in range(12) for k in range(j))
def high(p,q,t):
    x,y=sub(q,p)
    l=rt(t*t/(x*x+y*y)-O/4)
    return (p[0]+q[0])/2-y*l,(p[1]+q[1])/2+x*l
def F(t,s):return rt(4*t*t-sq(1-s))
def skeleton(t,s0,s2):
    s3=F(t,s0);s1=F(t,s2)
    Y=[(Z,Z),((1-s0)/2,s3/2),(1-s0,Z),(O,Z),None,(O,1-s1),
       (O,O),((1+s2)/2,1-s1/2),(s2,O),(Z,O),(s2/2,(1+s3)/2),(Z,s3)]
    Y[4]=high(Y[1],Y[5],t)
    return Y
def fam(t,k):
    # k = 0 half-turn branch, 1 long chain, 2 long chain with 1-4 contact.
    s=F(t,t)
    if k==2:return skeleton(t,t,F(t,s))
    q=t if k==0 else F(t,s)
    u=F(t,q)
    P=[(Z,Z),((1-t)/2,s/2),(1-t,Z),(O,Z),None,(O,1-u),
       (O,O),((1+q)/2,1-u/2),(q,O),(Z,O),None,(Z,s)]
    P[4]=high(P[2],P[5],t)
    P[10]=(high(P[8],P[11],t) if k==0 else (q/2,(1+s)/2))
    return P
def dC(t):
    X=fam(t,0)
    return dst(X,1,4)-t
def dL(t):
    X=fam(t,1)
    return dst(X,1,4)-t
def dH(t):
    X=fam(t,2)
    return dst(X,4,7)-t
def dscore(t,k):return score(fam(t,k))-score(fam(t,0))
def exact_root(fun,a,b,inc=False,rounds=70):
    a=i(a); b=i(b); s=1 if inc else -1
    check((s*fun(a)).b<0 and (s*fun(b)).a>0)
    for _ in range(rounds):
        x=(a+b)/2
        y=s*fun(x)
        if y.b<0:a=x
        elif y.a>0:b=x
        else:break
    return a.hull(b)
def out(q,n=23):
    v=10**n
    return '[%d,%d]/10^%d'%(q.a*v//L,-(-q.b*v//L),n)
def roots():
    a=exact_root(lambda t:dscore(t,1),'.37288','.37290',True)
    b=exact_root(dL,'.3734','.37341')
    c=exact_root(dH,'.37361','.37362')
    z=exact_root(dC,'.38206','.38208')
    for x,j in zip((a,b,z),('372888987655043','373408473927162','382069395660054')):
        check(x.a>i('.'+j).b and x.b<(i('.'+j)+i('1e-15')).a)
    print('Long chain overtakes half-turn',out(a))
    print('First extra contact',out(b))
    print('Second extra contact',out(c))
    print('End of half-turn',out(z))
    return a,b,c,z
BASE={(0,1),(1,2),(1,11),(2,3),(2,4),(4,5),(5,7),(6,7),(7,8),(8,9),(8,10),(10,11)}
CHA=(BASE-{(8,9)})|{(9,10)}
CHB=(CHA-{(2,4)})|{(1,4)}
def interior(P):
    for j in (1,4,7,10):
        for x in P[j]:check(val(x).a>0 and val(x).b<L)
    for j,k in ((2,0),(5,1),(8,0),(11,1)):
        x=val(P[j][k]);check(0<x.a and x.b<L)
def feasible(P,t,skip):
    interior(P)
    for j in range(12):
        for k in range(j+1,12):
            if (j,k) not in skip:
                d=sub(P[j],P[k])
                check(val(dot(d,d)-sq(t)).a>0)
def split(lo,hi,test,desc,limit=46):
    pending=[(rng(lo,hi),0)]; count=0
    while pending:
        t,d=pending.pop();count+=1
        try:test(t)
        except ValueError:
            if d>=limit:print('unresolved',desc,t);raise
            m=t.mid().a
            pending.extend([(I(t.a,m),d+1),(I(m,t.b),d+1)])
    print(desc, count,'boxes')
def early(e,four):
    # Near s2 all gaps other than the original incidences are positive.
    Q=base_q(e,four)
    for v in Q: check(v.a>=0)
    V=deltaX(e,Q,1,'TDTT' if four else 'TDTD')
    P=[((x+e*u)/(L0-sq(e)),(y+e*v)/(L0-sq(e))) for (x,y),(u,v) in zip(X0,V)]
    feasible(P,1/(L0-sq(e)),BASE|{(3,4),(0,11),(9,10),(5,6)})
def regular(t,k):
    P=fam(t,k)
    if k==0:
        omitted={(1,4),(7,10)}
        # analytically positive from t>s2
        skip={(3,4),(9,10),(0,11),(5,6)}
        feasible(P,t,BASE|omitted|skip)
    elif k==1:
        omitted={(1,4)}
        skip={(3,4),(0,11),(5,6),(8,9)}
        feasible(P,t,CHA|omitted|skip)
    else:
        omitted={(4,7)}
        feasible(P,t,CHB|omitted|{(2,4)})
        if (dst(P,2,4)-t).a<=0:
            y=J(t,O)
            check((dst(fam(y,k),2,4)-y).d.a>0)
    if (dst(P,1,4) if k<2 else dst(P,4,7)).a<=t.b:
        g=[dC,dL,dH][k]
        check(g(J(t,O)).d.b<0)
def compare(t,k,A):
    y=J(t,O);D=dscore(y,k)
    if k==1 and t.b>=A.a and t.a<=A.b:
        check(D.d.a>0)
        return
    sign=1 if k==2 or t.a>=A.b else -1
    if (sign*D.v).a>0:return
    m=t.mid()
    check((sign*(dscore(m,k)+(t-m)*D.d)).a>0)
def tops(A,B,C,ZETA):
    start=T0+i('.0002')
    Y=fam(B,1)
    v=sub(Y[5],Y[1]);w=sub(Y[4],Y[1])
    check((v[0]*w[1]-v[1]*w[0]).a>0)
    check((dscore(B,1)-i('.01525')).a>0 and (dscore(B,1)-i('.01526')).b<0)
    check(dscore(J(A,O),1).d.a>0)
    for k in (0,1):
        split(0,'.039',lambda e:early(e,k),'scaled feasibility '+str(k))
        split(start,(B if k else ZETA),lambda t:regular(t,k),'regular feasibility '+str(k))
    split(B,C,lambda t:regular(t,2),'third feasibility')
    split(start,B,lambda t:compare(t,1,A),'score before s4')
    split(B,C,lambda t:compare(t,2,A),'score s4 to s5')
def short(t,s,corner):
    return skeleton(t,s,F(t,F(t,s))) if corner else skeleton(t,t,s)
def condition(t,s,corner):
    X=short(t,s,corner)
    return dst(X,4,7)-t
def radial(t,s,corner):
    if corner:return t*t-s*s
    return t*t-(sq(1-F(t,t))+s*s)/4
def modified(t,s,corner,a):
    X=short(t,s,corner)
    if corner:X[3]=(O,a)
    else:
        u=F(t,t)
        d=rt(s*s+sq(1-u))
        X[10]=(s/2+(1-u)*a/d,(1+u)/2-s*a/d)
    return X
def impact(T,U,corner):
    gs=condition(T,J(U,O),corner).d
    gt=condition(J(T,O),U,corner).d
    du=-gt/gs
    y=J(T,O);s=J(U,du)
    h=radial(y,s,corner)
    return du,h.d
def near5(C,corner,extent='.3736193'):
    T=C.hull(i(extent))
    left=rng('.37360',extent)
    x=C if corner else F(C,F(C,C))
    def checkvar(z):
        y=J(z,O)
        check(condition(left,y,corner).d.b<0)
        X=short(left,z,corner)
        # The other circle intersection for label 4 has y below
        # the neighborhood. Its y is below the midpoint ordinate.
        check(((X[1][1]+X[5][1])/2+i('.0025')-fam(C,2)[4][1]).b<0)
    split(x-i('.0025'),x+i('.0025'),checkvar,'implicit uniqueness '+str(corner))
    U=x+rng('-.00001','.00001')
    check(condition(T,x-i('.00001'),corner).a>0)
    check(condition(T,x+i('.00001'),corner).b<0)
    du,p=impact(T,U,corner)
    check(p.a>0)
    # Differentiate with respect to w=sqrt(t-C)
    w=rt(I(0,(T-C).b)); a=w*rt(p)
    t=J(T,2*w);s=J(U,2*w*du)
    y=J(a,p/rt(p))
    P=modified(t,s,corner,y)
    check(all((val(x)-z).mag()<i('.0025').a for a,b in zip(P,fam(C,2)) for x,z in zip(a,b)))
    feasible(P,t,CHB|{(4,7)})
    if not corner:check((dst(P,9,10)-t).d.a>0)
    ds=(score(P)-score(fam(t,0))).d
    print('radial derivative, score derivative relative to half-turn',p,ds)
    low,high=(('-21.182','-17.704') if corner else ('-12.065','-10.608'))
    check(ds.a>i(low).b and ds.b<i(high).a)
    u0,p0=impact(C,x,corner)
    X=modified(J(C,Z),J(x,Z),corner,J(Z,rt(p0)))
    coefficient=-score(X).d
    low,high=(('19.537852255','19.537852265') if corner else ('11.404576585','11.404576595'))
    check(coefficient.a>i(low).b and coefficient.b<i(high).a)
    print('Leading coefficient',coefficient)
    return ds
def final_score(t,corner=False):
    x=t if corner else F(t,F(t,t))
    a=exact_root(lambda s:condition(t,s,corner),x-i('.00002'),x+i('.00002'),False,93)
    P=modified(t,a,corner,rt(radial(t,a,corner)))
    return score(P)-score(fam(t,0))
def finish(C):
    b=near5(C,False);a=near5(C,True)
    check(a.b<b.a and b.b<0)
    D=exact_root(final_score,'.37361912','.37361914',False,62)
    print('Half-turn returns',out(D))
    for x,j in zip((C,D),('373619027965296','373619132118757')):
        check(x.a>i('.'+j).b and x.b<(i('.'+j)+i('1e-15')).a)
    check((dscore(C,2)-i('.00366')).a>0)
    check((dscore(C,2)-i('.00367')).b<0)
    return D
if __name__=='__main__':
    A,B,C,ZETA=roots()
    tops(A,B,C,ZETA)
    finish(C)
    local()
