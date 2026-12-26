"""Ten-site depth-two opening. Run beside local16.py, without -O."""
import local16 as m
from local16 import A,B,C,D,ZERO,K,dot,null

def check():
    L=2*A+C
    X=[(ZERO,ZERO),(ZERO,2*A),(B,A),(C,L),(A,D),(D,A),(D,L-B),
       (2*A,ZERO),(L,C),(L,L)]
    original=m.X,m.n,m.L
    try:
        m.X,m.n,m.L=X,10,L
        R=m.rows()
        assert len(R)==21 and sum(j>=0 for i,j in R)==13
        rank,w=m.stress(R)
        assert rank==19
        v,=null(R.values())
        assert v[10]==v[11]==K(1,0,-1)/2
        assert v[14]==v[17]==K(1)
        assert not any(x for i,x in enumerate(v) if i not in [10,11,14,17])
        R1={e:r for e,r in R.items() if e[1]<0 or not any(m.dif(v,*e))}
        assert set(R)-set(R1)=={(4,5),(5,7),(5,8),(7,8)}
        H1={e:r for e,r in R1.items() if 7 not in e and 8 not in e and e not in [(1,4),(3,4)]}
        rank,w=m.stress(H1)
        assert rank==12 and len(H1)==13
        u=null(H1.values())[3]
        assert all(dot(r,u).sign()>=0 for r in R1.values())
        assert all(any(m.dif(u,i,j)) for i,j in R1 if j>=0)
        # Both velocity signs are feasible. Pair (4,5) gains strictly under
        # either sign, so convexity rules out local maximality of the score.
        assert any(m.dif(v,4,5)) and not dot(R[4,5],v)
    finally:
        m.X,m.n,m.L=original
    print('PASS. 10 sites, 13 contacts, 8 wall rows, rank 19, depth 2.')
    print('A two-sided feasible segment excludes local score maximality.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    check()
