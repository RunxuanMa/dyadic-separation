"""Exact checks over Q(sqrt(3)).  Store (x,y) as (x,y/sqrt(3))."""
from fractions import Fraction as Q
from itertools import combinations, product

def add(a, b):
    return (a[0]+b[0], a[1]+b[1])

def scale(k, a):
    return (k*a[0], k*a[1])

def sub(a, b):
    return add(a, scale(-1, b))

def normsq(d):
    return d[0]**2 + 3*d[1]**2

def det(u, v):
    return u[0]*v[1] - u[1]*v[0]

directions = ((2,0), (1,1), (-1,1), (-2,0), (-1,-1), (1,-1))

def verify(r, radius=8):
    # tan(theta/2) = sqrt(3) r
    b0 = (1-3*r*r)/(1+3*r*r)
    b1 = 2*r/(1+3*r*r)
    c, h = (b0+3*b1)/2, (b0-b1)/2
    w = (b0, -b1)
    lam, mu = (1/h+1/c)/4, (1/h-1/c)/4
    left, right = 2*c*lam, 2*c*mu
    assert lam > mu > 0 and left-right == 1
    assert 2*c > 1 and 0 < h < Q(1,2)

    def site(i,j):
        if j == 0:
            return (Q(i,2)+(2*c-1 if i>0 else 0), Q(0))
        if j < 0:
            u,v = site(i,-j)
            return (u,-v)
        a = (c+Q(j-1,2), h+Q(j-1,2))
        if i == j:
            return a
        if i < j:
            return add(sub(a,w),(Q(i-j+2,2),0))
        return (2*c+Q(i-2,2), Q(j,2))

    def force(p,q):
        (x,j),(y,k) = sorted((p,q), key=lambda t: (abs(t[1]),t[0]))
        if j == k == 0:
            if y <= 0: return left
            if x >= 2: return right
        if x == abs(j) and y == abs(k) and abs(j)<abs(k):
            return 1 if j else lam
        if j == 0 and x == 2 and y == 1: return mu
        return 0

    def missing(p,q):
        (x,j),(y,k) = sorted(((x,abs(z)) for x,z in (p,q)),
                             key=lambda t:(t[1],t[0]))
        if j==k: return x==j
        if j: return x==j and y==x-1
        return x<0 and y==x+1

    sites = [(i,j) for i,j in product(range(-2*radius,2*radius+1),
                                       range(-radius,radius+1)) if (i+j)%2==0]
    contacts, rails = {}, {}
    for p in sites:
        z = site(*p)
        contacts[p] = {}
        balance = (0,0)
        for delta in directions:
            q = add(p,delta)
            d = sub(site(*q),z)
            length = normsq(d)
            assert length >= 1 and (length>1)==missing(p,q)
            f = force(p,q)
            assert not f or length==1
            balance = add(balance, scale(f,d))
            if length==1:
                contacts[p][q]=d
        assert balance == (0,0)
        # A single site surrounded by its neighbours has no nonzero
        # expansive velocity.  Check cyclic angles without trigonometry.
        ds = list(contacts[p].values())
        assert all(det(ds[i-1],ds[i])>0 for i in range(len(ds)))
    for p,q in combinations(sites,2):
        if sub(p,q) not in directions:
            assert normsq(sub(site(*p),site(*q)))>1

    # For a patch with exterior fixed, first mark any unbroken straight
    # unit ray to the exterior. Along it the velocity projection is <= 0.
    for p in sites:
        rails[p]=[]
        for q,d in contacts[p].items():
            z,step=q,sub(q,p)
            while z in contacts and contacts[z].get(add(z,step))==d:
                z=add(z,step)
            if z not in contacts:
                rails[p].append(d)

    # A neighbour with a known nonpositive projection in direction d
    # transmits this one bound backwards along a contact in direction d.
    # The two positive multipliers are tested by oriented determinants.
    def implied(ds,d):
        if d in ds: return True
        return any(det(a,b)>0 and det(a,d)>=0 and det(d,b)>=0
                   for a,b in product(ds,repeat=2))

    rounds=0
    while True:
        extra=[]
        for p in sites:
            for q,d in contacts[p].items():
                if d not in rails[p] and implied(rails[q],d):
                    extra.append((p,d))
        if not extra: break
        for p,d in extra:
            rails[p].append(d)
        rounds+=1
    for p in sites:
        assert all(implied(rails[p],d) for d in ((1,0),(-1,0),(0,1),(0,-1))), p
    print("r, sites, exact pairs, rigidity rounds",r,len(sites),len(sites)*(len(sites)-1)//2,rounds)

if __name__=="__main__":
    for r in (Q(1,90),Q(1,400),Q(1,10**5)):
        verify(r)
