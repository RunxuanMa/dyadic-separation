"""Signed-cut identities. Integer data, independent edge and vertex sums."""
from fractions import Fraction as Q
from itertools import product


def check_cut(a, b, shift):
    # None of the projected loads at the endpoints is included twice.
    # Verticals have d_x=0 and opposite contributions at the same cut.
    sites = [(0,0), (2,1), (3,-1), (3,1), (5,3), (8,0), (2,2)]
    edges = [(0,1,a), (1,2,b), (0,2,5), (3,2,8), (2,5,3),
             (4,3,7), (1,6,a), (4,5,2), (6,3,b)]
    values = [0, 1, -1, 4, 8, 3, 2, 5, 0]
    div = [0]*len(sites)
    R = [0]*8
    for i, j, l in edges:
        x,y = sites[i]
        u,v = sites[j]
        q = l*(v-y)
        div[i] += q
        div[j] -= q
        if x > u:
            x,u,q = u,x,-q
        for s in range(x,u):
            R[s] += q
    assert all(R[x] == sum(v for (p,_),v in zip(sites,div) if p <= x)
               for x in range(8))
    assert sum(values[x]*f for (x,_),f in zip(sites,div)) == -sum(
        (values[s+1]-values[s])*(r-shift) for s,r in enumerate(R))
    I = [0]
    for r in R:
        I.append(I[-1]+r)
    assert sum(r*r for r in R) == R[-1]*I[-1]-sum(
        I[s]*(R[s]-R[s-1]) for s in range(1,8))


def by_row():
    for q in product((0, 1, 3), repeat=5):
        v = [Q(1), Q(-2), Q(1,7), Q(4,5), Q(-14,9), Q(2)]
        simple = sum(l*(v[i+1]-v[i]) for i,l in enumerate(q))
        parts = q[-1]*v[-1]-q[0]*v[0]+sum(
            (q[i-1]-q[i])*v[i] for i in range(1,5))
        assert simple == parts
        assert max(q) <= min(q) + sum(abs(b-a) for a,b in zip(q,q[1:]))
    for e in (Q(0), Q(1,40)):
        h_star = (-4+e)/7
        assert 1+2*h_star < 0
        assert h_star+(e-1)/2 < -1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for a,b,s in product(range(5),range(5),range(-3,4)):
        check_cut(a,b,s)
    by_row()
    print("SignedPorts: 175 force/cut tests and 243 row cancellations OK.")
