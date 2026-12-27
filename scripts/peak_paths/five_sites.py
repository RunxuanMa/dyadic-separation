"""Sparse rational regression checks for FiveBuild and SixOrbits.

The phase inequality uses the separate universal certificate five_check.py.
Here the samples check the cut geometry, not optimality at any fixed n.
"""
from fractions import Fraction as F
from math import gcd

from six_sites import orbit, step

if not __debug__:
    raise SystemExit("Run without -O")


def distribution():
    low = F(17320508075,10**10)
    high = low + F(1,10**10)
    assert low*low < 3 < high*high
    for s in (low,high):
        U = [-2+3*s,5*(s-1),1+2*s,3*s,-1+4*s,3+4*s,(2+s)*(-2+3*s)]
        assert all(0 < a < b for a,b in zip(U,U[1:]))
        assert max((b/a)**2 for a,b in zip(U,U[1:])) < F(280476,100000)
        v = [5*(s-1),3*s,3+4*s,5*(1+s)]
        assert max((b/a)**2 for a,b in zip(v,v[1:])) == (v[2]/v[1])**2
        assert F(365071,100000) < (v[2]/v[1])**2 < F(365072,100000)
        e = (s-1)/2
        a = 1-e-s/5
        assert e-a-F(2,10000) > F(782,10000)
    terms = list(orbit(5,5,12))
    assert terms[:4] == [18,208,2688,36668]
    assert [(terms[i+4]-terms[i]) % 256 for i in range(4)] == [192,152,0,200]
    assert [(terms[i+8]-2*terms[i+4]+terms[i])//2 % 128
            for i in range(4)] == [32,64,96,64]
    for d in range(7,16):
        mod = 2**d
        def image(x,y):
            out = set()
            for _ in range(2*mod):
                out.add((x+1)*(y+1)//2 % mod)
                x,y = step(x,y)
                x %= 2*mod
                y %= 2*mod
            return out
        new = image(5,5)
        assert {x for x in range(0,mod,8)} <= new
        big = new | image(0,3) | image(3,4)
        assert {x%8 for x in big} == {0,1,2,3,4,7}
        assert len(big) == 5*mod//8+len({x*x%(mod//16) for x in range(mod//16)})
        full = big | image(-2,3) | image(1,2) | image(-1,4)
        assert full == {x for x in range(mod)
                        if x%8 != 1 or x%32 == 1 or x%128 == 113}


def check(M,k,q_start):
    assert 3*k*k-M*M == 50 and gcd(M,k) == 5
    assert k%2 == M%2 == 1
    N = 2*M*k//5
    Z = 2*pow(k//5,-1,M//5)*(k//5)
    T = Z-1

    def conj(a,b):
        return (b-T*a)%5,(T*b+(1-T*T)*a)%N

    def reflect(a,b):
        return -a%5,(-b-1)%N

    q = q_start
    while True:
        c = Z-q
        layers = [(a,b) for a,b in [conj(1,c+j) for j in (-1,0,1)]]
        off = (layers[0][1]+c+T+1)%N
        if layers[1][0] == 4 and 40*N <= 100*off <= 43*N:
            break
        q += 1
        assert q < q_start+10000
    assert 100*q < N
    P = F(331821,10**6)
    R = F(234633,10**6)
    eps = F(1,10000)
    mass = {(0,0):F(1,2)}
    for a,x,p,r in [(1,c-1,P,R),(2,c+T,P+eps,R-eps)]:
        for j,val in zip((-1,0,1),(p,1-p-r,r)):
            mass[a,(x+j)%N] = val
    mass.update({reflect(*u):v for u,v in list(mass.items())})
    assert len(mass) == 14
    mid = [F(0),c-F(1,2),c+T+F(1,2),-c-T-F(1,2),-c+F(1,2)]
    high = [(mid[i]+Z-mid[(i+1)%5])%N for i in range(5)]
    assert high[0] == high[4] == q+F(1,2)
    assert high[1] == high[3] == 0
    assert high[2] == 5*Z-2*q-1
    assert all(0 <= x < N//2 for x in high)
    def label(a,b,step):
        x = mid[a]
        def offset(z):
            return (z-x+N//2)%N-N//2
        arg = offset(b)
        return sum(val*((v == (a+1)%5 and arg > offset(w-step))
                       -(v == a and arg > offset(w)))
                   for (v,w),val in mass.items())

    signed = {}
    bad = set()
    for j,(a,b) in enumerate(layers):
        assert a == (3+j)%5
        x = (b+F(1,2)-mid[a])%N
        assert x == off-j+(high[0] if j == 2 else 0)
        if j < 2:
            bad.add((a,b))
            bad.add(((-a-1)%5,(-b-Z)%N))
        left = F(1+j,3) if j < 2 else F(0)
        right = F(j,5)
        signed[a,(b-1)%N] = left
        signed[a,b] = -(2 if j < 2 else 1)-left-right
        signed[a,(b+1)%N] = right
    signed.update({reflect(*u):v for u,v in list(signed.items())})
    assert len(signed) == 18 and not signed.keys() & mass.keys()
    exceptional = {u for u,v in signed.items() if v}
    exceptional.update([(0,0),(0,N-1)])
    cuts = [set([0,N]) for _ in range(5)]
    for a,b in mass.keys() | signed.keys():
        for j in [0,1]:
            cuts[a].add((b+j)%N)
            for step in (T,Z):
                cuts[(a-1)%5].add((b-step+j)%N)
    for a,b in exceptional:
        i,j = conj(a,b)
        assert conj(i,j) == (a,b)
        cuts[i].update([j,j+1])
    blocks = []
    for a in range(5):
        pts = sorted(cuts[a])
        for b,end in zip(pts,pts[1:]):
            h,y = label(a,b,T),label(a,b,Z)
            assert h == label((-a-1)%5,(-b-T)%N,T)
            assert y == label((-a-1)%5,(-b-Z)%N,Z)
            assert (h not in (0,1)) == (conj(a,b) in exceptional)
            assert y == h+mass.get(((a+1)%5,(b+T)%N),0)
            assert y == 0 or y >= eps
            if (a,b) in bad:
                assert label(*conj(a,b),Z) == eps and b+1 == end
            blocks.append((a,b,end,h,y))
    assert sum((end-b)*y for _,b,end,_,y in blocks) == 5*Z
    assert sum((end-b)*h for _,b,end,h,_ in blocks) == 5*T
    for w,eta in [(2,0),(0,1)]:
        slope = F(w+5*eta,5*Z)
        V = [F(0)]
        for i in range(5):
            V.append(V[-1]+w*(i == 2)+eta-slope*high[i])
        assert V[-1] == 0
        def phi(a,b):
            t = (b-mid[a])%N
            ans = V[a]+slope*t
            if not t:
                ans -= (w-slope*N)/2
            for (v,z),val in signed.items():
                if a == v and (z+F(1,2)-mid[a])%N < t:
                    ans += val*w/2
            return ans
        def delta(a,b):
            return phi((a+1)%5,(b+Z)%N)-phi(a,b)
        total = 0
        for a,b,end,h,y in blocks:
            u = delta(a,b)
            assert u == delta(a,end-1)
            assert u == delta((-a-1)%5,(-b-Z)%N)
            if not y:
                if u < eta:
                    assert (a,b) in bad
                total += (end-b)*u
        assert abs(total-w*(N-5*Z-high[2])-eta*(5*N-5*Z)) < 100
    return len(blocks)


if __name__ == "__main__":
    distribution()
    M,k = 5,5
    tests = pieces = 0
    for j in range(1,16):
        M,k = step(M,k)
        if j >= 4:
            for base in (k//4,k,2*k,5*k):
                pieces += check(M,k,base)
                tests += 1
    print(f'Passed distribution checks and {pieces} cut pieces for {tests} placements')
