"""Additional bounds on the one-sided coefficients quoted in the text."""
from verify_middle import J,Z,O,i,rt,check,score,fam,roots,F,T0,impact,grad,ref,modified,rot,sub,dst,sq
def inrange(v,a,b):
    print(a,'<',v,'<',b)
    check((v-i(a)).a>0 and (v-i(b)).b<0)
def calculations():
    a,b,c,s7=roots()
    t=J(T0,O)
    v=1-F(t,t)
    r=t*t/(t*t+v*v)-O/4
    g=grad(ref(),1)
    k2=-2*(g[0]*t.v+g[1]*v.v)*rt(r.d)
    inrange(k2,'16.02025235','16.02025237')
    inrange(score(fam(J(b,O),1)).d,'-61.99717','-61.99716')
    inrange(score(fam(J(b,O),2)).d,'-170.41117','-170.41116')
    for corner in [False,True]:
        x=c if corner else F(c,F(c,c))
        _,p=impact(c,x,corner)
        P=modified(c,x,corner,J(0,rt(p)))
        inrange(-score(P).d,*([('11.40457658','11.40457660'),('19.53785226','19.53785227')][int(corner)]))
if __name__=='__main__':calculations()
