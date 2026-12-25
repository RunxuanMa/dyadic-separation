"""Exact checks for the side choices in row II. Uses only standard library."""
from verify_middle import i,rng,J,Z,O,check,I,rt,rot,sub,norm
def value(z,k,a,b):
    t=(2*rt(1+3*z*z)-1)/3
    u=(1-t)/2
    # Local choice a=0/1 on side zero, b on side k.
    def points(f,s):
        return [rot((1-x if f else x,y),s,O) for x,y in [(u,z),(1-t,Z)]]
    return sum(norm(sub(p,q)) for p in points(a,0) for q in points(b,k))
def diff(z):
    return (2*value(z,1,0,0)-value(z,1,0,1)-value(z,1,1,0),value(z,2,0,0)-value(z,2,0,1))
def verify():
    # On a circular binary word the two kinds of changes are equinumerous.
    # Both penalties vanish to at least order two at z=0 by symmetry.
    stack=[rng('0','.184')]
    n=0
    while stack:
        v=stack.pop()
        n+=1
        a,b=diff(J(v,O))
        if v.a==0:
            if a.e.a>0 and b.e.a>0:continue
        else:
            m=v.mid()
            aa,bb=diff(m)
            if (aa+(v-m)*a.d).a>0 and (bb+(v-m)*b.d).a>0:continue
        m=v.mid().a
        check(v.a<m<v.b)
        stack.extend((I(v.a,m),I(m,v.b)))
    print("Row II: both penalties positive, subdivision nodes",n)
if __name__=='__main__':verify()
