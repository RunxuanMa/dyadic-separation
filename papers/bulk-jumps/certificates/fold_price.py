"""Independent rational checks of ConeRows, FoldPrice and FoldArray."""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from collections import defaultdict
from sharp_slip import nonnegative


def hit():
    # Enumerate whole paths by their urn probabilities without using
    # the forward/backward conditional bounds in ConeRows.
    total = 0
    for length in range(1, 10):
        paths = []
        for signs in product((-1,1),repeat=length):
            R = signs.count(1)
            paths.append((R, signs, F(1, (length+1)*comb(length,R))))
        for low in range(length+1):
            for high in range(low, length+1):
                drift = defaultdict(F)
                mass = F(0)
                for R, signs, weight in paths:
                    if low <= R <= high:
                        r = 0
                        mass += weight
                        for k, s in enumerate(signs):
                            if k:
                                drift[k,r] += weight*(s-signs[k-1])
                            r += s > 0
                assert mass == F(high+1-low, length+1)
                for k in range(1,length):
                    assert sum(abs(drift[k,r]) for r in range(k+1)) <= F(3, k+1)
                total += 1
    return total


def row_fee():
    # All profiles of five interior sites, padded by zero.
    count = 0
    def end(row):
        return sum(map(min,row,row[1:]))
    for p in product(range(5), repeat=5):
        row = (0,0)+p+(0,0)
        diff = [abs(x-y) for x,y in zip(row,row[1:])]
        hi = [max(x,y,z) for x,y,z in zip(row,row[1:],row[2:])]
        assert end([0]+hi+[0])-end(row) >= sum(diff)
        max_p, v2, energy2 = max(p), sum(diff), sum(x*x for x in diff)
        assert v2%2 == 0
        if max_p:
            q = energy2//(2*max_p*max_p)
            slack = v2//2 - q*max_p
            assert slack >= 0 and 2*slack**2 >= energy2-2*q*max_p*max_p
        count += 1
    return count


def minimizer():
    # Minimize the square, an exact rational expression, for integer
    # dimensions. Also check the comparison with both neighbors.
    count = 0
    for a,w in product(range(201),range(1,19)):
        P,Q = (2*a+w)*w, a*a
        cost2 = lambda n: F((n*P+Q)**2,n)
        bound = Q//P + 3
        winner = min(range(1,bound+1), key=cost2)
        assert winner*w <= a+w
        assert (winner-1)*winner*P*P <= Q*Q <= winner*(winner+1)*P*P
        for n in (winner, winner+1, 2*bound):
            assert cost2(n)>=4*P*Q
            assert (cost2(n+1)<cost2(n)) == (n*(n+1)*P*P<Q*Q)
        count += 1
    return count


def wave():
    """Half-step indices as in FoldArray. B is wider than the test chain."""
    count, last_gaps, lids = 0, 0, 0
    for N in range(1, 25):
        transitions = set()
        for W in range(2, 20):
            def state(j,r):
                if j < 0 or not (-2*N*W <= r <= 3*N*W+j):
                    return 'o', 0
                d,u = divmod(r,W)
                if j < W-1:
                    if d < 0:
                        return 'f', 0
                    if d >= N:
                        return 'f', 2*N
                    return 'f', 2*d+1+(u>j)
                return 'g', int(0<=r<=(N-1)*W+j)

            for j in range(-1, W+2):
                # Include outside, both side boundaries and the old last gap.
                lo,hi = -2*N*W-4, 3*N*W+W+4
                states = [state(j,r) for r in range(lo,hi+1)]
                future = [state(j+1,r) for r in range(lo,hi+1)]
                transitions.update((2,x,y) for x,y in zip(states,states[1:]))
                transitions.update((-1,x,y) for x,y in zip(states,future))
                transitions.update((1,x,y) for x,y in zip(states,future[1:]))
                if 0 <= j <= W-2:
                    codes = [idx for lab,idx in states if lab=='f']
                    assert codes[0]==0 and codes[-1]==2*N
                    assert all(y-x in (0,1) for x,y in zip(codes,codes[1:]))
                    assert sum(i%2 for i in codes)==N*(j+1)
                    count += 1
                    if j == W-2:
                        assert sum(0<i<2*N and i%2==0 for i in codes)==N-1
                        last_gaps += 1
                if j == W-1:
                    assert sum(v for _,v in states)==N*W
                    lids += 1
        for t in (4*N+1, 4*N+2, 10**6):
            # D=4*N/(1+t^2), r*=2t/(1+t^2)
            den, D, rstar = 1+t*t, 4*N, 2*t
            def vec(s):
                lab,idx = s
                if lab=='f':
                    return 2*(N-idx), D+rstar*(idx%2)
                if lab=='g':
                    return 0, 3*D+rstar*idx
                return 0,0
            for step,s,z in transitions:
                p,q = vec(s),vec(z)
                dx,dy = q[0]-p[0],q[1]-p[1]
                base=step*dx*den+dx*dx+dy*dy
                extra = 0 if step==2 else den*dy
                assert nonnegative(base, extra), (N,t,step,s,z)
                if step==2 and s[0]==z[0]=='f':
                    assert base==0
    return count,last_gaps,lids


if __name__ == '__main__':
    print("urn intervals", hit(), "profiles", row_fee(), "aspect ratios", minimizer())
    print("chains / last active / pooled rows", wave())
