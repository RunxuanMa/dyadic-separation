"""Horizontal second differences on the primitive orbit D=23.

Units of phase are modulo one half. Endpoints of all relevant cells are
sorted in the quadratic field. There is no discretization of the argument.
"""
from signed import s, field, mod1
from functools import lru_cache

assert __debug__
L = (7-s)/23
K = 1/(1-4*L)
theta = 23/(4*s)
J = 120
half = field(".5")
lo, hi = L/2, field(".25")-L/2
bands = [(field(a), field(b)) for a,b in
         [(0,".001"), (".114",".115"), (".131",".157"), (".228",".25")]]
assert field(".114") < lo < field(".1149") < field(".132") < hi
assert field(".132") < half-3*L/2 < field(".157")
assert field(".228") < L
h = field(".264")-L
assert 0 < h < L/2 and 2*theta*(L-2*h)>1
assert field(".31")*2*theta*K > field(".013")/field(".008")
assert 2-2/s > field(".84") and field("1.414")*field("1.414") < 2
t = field(".414")
assert 2*(t+t*t*t/3+t*t*t*t*t/5+t*t*t*t*t*t*t/7)>field(".88")
assert field(".84")*(t+field(".88"))/2>field(".54")
assert field(".041")*field(".54")*2*K*23/64 > field(".189")


def half_mod(x):
    return mod1(x*2)/2


@lru_cache(None)
def shift(j):
    return half_mod(j*L)


def dist(x):
    t = half_mod(x)
    return min(t,half-t)


cuts = {half_mod(r-shift(j)) for r0 in (lo,hi,L) for r in (r0,-r0)
        for j in range(-J,J+1)}


def check(x):
    dm = {j:dist(x+shift(j)) for j in range(-J,J+1)}
    def diff(j):
        assert dm[j] not in (L,lo,hi)
        return int(dm[j]<L)+2*int(dm[j]<lo)-8*L
    D = {0:field(0),1:field(0)}
    for j in range(1,J+1):
        D[-j] = 2*D[1-j]-D[2-j]+diff(1-j)
        if j < J:
            D[j+1] = 2*D[j]-D[j-1]+diff(j)
    neg = [i for i in range(-J,0) if lo<dm[i]<hi]
    pos = [j for j in range(1,J+1) if lo<dm[j]<hi]
    return max((i*D[j]-j*D[i])/(j-i) for i in neg for j in pos)


if __name__ == "__main__":
    for a,b in bands:
        ends = sorted({a,b}|{t for t in cuts if a<t<b})
        worst = min(check((x+y)/2) for x,y in zip(ends,ends[1:]))
        assert worst > field(".0417")
        print("distance",a.decimal(),b.decimal(),len(ends)-1,"cells, gain",worst.decimal())
