"""Exact local checks for MotionPaths and CapBlocks, standard Python.
The asymptotic short-edge and path estimates are proved in the notes.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

def local_motion():
    """Frame with one contact vector (1,0), test splitting of both endpoints."""
    count=0
    for a,b,c,d in product(range(-5,6), repeat=4):
        # velocities (a,c) and (b,d)
        near=a*b>0 or (a==b==0 and c*d>0)
        if a==b:
            work=[(a-b)*a+(c-d)*c,(b-a)*b+(d-c)*d]
            assert sum(work)==(a-b)**2+(c-d)**2
            if not near:
                assert a==b==0 and min(work)>=0
                if c: assert work[0]>0
                if d: assert work[1]>0
        elif a>b:
            if not near: assert a>=0>=b
            assert a-b>0
        else:
            # First endpoint retained without second, no outbound arrow
            if not b>a>0: assert -a>=0
            if not a<b<0: assert b>=0
        count+=1
    return count

def margins():
    count=0
    # m=2^j in units of a^{-1}, d=2^s. Extra growth factor L.
    # h=H*2^(4t), H=a^2, delta_h=a/2^(3t), b=a^2.
    for i in range(1,30):
        a=Q(1,2**i)
        for s in range(6):
            for k in (1,4,7,13):
                d=2**s
                m=d*2**(5*i+k)
                b=a*a
                D=Q(d,m*a**5)
                assert D==Q(1,2**k)
                assert Q(d,m*a)==b*b*D
                for t in range(i//2+1):
                    h=b*2**(4*t)
                    sq=a*2**(2*t)
                    eps=a/2**(3*t)
                    assert sq*sq==h
                    assert eps*sq==b/2**t
                    assert Q(d,m)/(h*eps)==D*b/2**t
                    assert eps**2>=a**5
                    count+=1
    return count

def signs():
    count=0
    # Cartesian coordinates with sqrt(3) bounded from below by 17/10.
    # The three possible steps in the right-hand graph frame in CapBlocks.
    for den in (2,3,10,100,1000,10000):
        for num in range(1,den//4+1):
            slope=Q(num,den)
            tol=slope/20
            for dx,dy in product((-tol,tol),repeat=2):
                for x,y in [(-1,0),(-Q(1,2),-Q(17,20)),(Q(1,2),-Q(17,20))]:
                    assert x+dx+y+dy<=-Q(3,10)
                    assert y+dy+slope*(x+dx)<-slope/2
                    count+=1
    return count

# An intact triangular lattice at the left of a right-hand tangent.
# Coordinates (s,j) mean (s+j/2, sqrt(3)*j/2).
def twice_dot(u,v):
    return 2*(u[0]*v[0]+u[1]*v[1])+u[0]*v[1]+u[1]*v[0]

def add(u,v):
    return u[0]+v[0],u[1]+v[1]

def sub(u,v):
    return u[0]-v[0],u[1]-v[1]

U=tuple(v for v in product(range(-1,2),repeat=2) if twice_dot(v,v)==2)
assert len(U)==6

def block_test(R):
    # Radius R, horizontal outward normal (1,0) at the middle.
    # Include integer perturbations of incidence of the discrete hole by varying R.
    # Start at radial distance at most R+2 and angular margin at least pi/6 minus arctan(sqrt(3)/7).
    # p_+ = (1,0)+(0,1)/2 inside the positive angular sector.
    steps_checked=0
    reached=[set(),set(),set()]
    for j in range(-R,R+1):
        s0=isqrt(max(0,4*R*R-3*j*j))
        for s in range((s0-j)//2-1,(s0-j)//2+7):
            u=(s,j)
            if s+j<=0 or s<=0 or 7*abs(j)>(2*s+j):continue
            if 2*R*R<=twice_dot(u,u)<=2*(R+2)**2:
                reached[0 if 25*abs(j)<=R else (1 if j>0 else 2)].add(u)
    normals=[(1,0),(2,1),(3,-1)]
    # Enlarge test set to both angular sides, staging priorities as in section 4.
    for k in (1,2,0):
        todo=list(reached[k])
        while todo:
            p=todo.pop()
            assert p[0]>0 and p[0]+p[1]>0
            for u in U:
                if twice_dot(normals[k],u)>0:continue
                v=add(p,u)
                if twice_dot(v,v)<2*R*R:continue
                if k and 25*abs(v[1])<=R:
                    reached[0].add(v)
                elif v not in reached[k]:
                    reached[k].add(v)
                    todo.append(v)
    w={}
    for k in (2,1,0):
        v=normals[k]
        for p in reached[k]:
            w[p]=(-v[0],-v[1]) if k else (-25,0)
    for p,v in w.items():
        for u in U:
            y=add(p,u)
            if twice_dot(y,y)<2*R*R:continue
            z=w.get(y,(0,0))
            if z==v:continue
            assert twice_dot(u,sub(z,v))>=1
            steps_checked+=1
    return len(w),steps_checked

if __name__=='__main__':
    print('velocity splittings',local_motion())
    print('dyadic margins',margins())
    print('perturbed directions',signs())
    sizes=[block_test(r) for r in (80,81,99,127,137,299,511,719,997,1201)]
    print('lattice sites and directed cross edges',tuple(map(sum,zip(*sizes))))
