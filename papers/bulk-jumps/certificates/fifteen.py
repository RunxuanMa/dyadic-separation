"""D=23 four-atom level. Exact window geometry and perturbation."""
from signed import s, field, mod1

assert __debug__
z = (16+s)/23
L = 1-z
e = 1-4*L
a = L/4
theta = 23/(4*s)
K = 1/e
r4 = 4*K
c = 23*s/128
mu4 = theta*(K-1)-r4
half = field(".5")
assert theta*L < 1 and 0 < e < L
assert c*field(".013")*4*(1+K) < field(".21")
assert field(".013")*4*(1+K) < field(".31")*field("2.2")
assert K-field("2.2")*L > field("11.4")
assert e < field(".084") and 1/theta-L+e < field(".157")
assert field(".157")/field("10.4") < field(".016")
assert (2*field(".157")+e)/field("11.4") < field(".035")
assert field(".008")*field(".016")*8+2*field(".035") < 9*field(".008")
assert field(".013")*9 < field(".31")
assert 4*e*field("2.2") < field("11.4")/8
assert field("2.2")*e < field(".185")

I0 = half-L-(15*L-3)
I1 = -half+3*L/2
width = I1-I0
assert -3*L/4 < I0 < I1 and width > field(".008")
assert half-L < I1+15*L-3 < 5*L/4
cuts = []
for shift in (field(0), half):
    for j in range(1, 16):
        x = mod1(I0+shift+j*L)
        cuts.extend([x, mod1(L-x-width)])
cuts.sort()
sep = min(y-x for x,y in zip(cuts, cuts[1:]+[cuts[0]+1]))
assert sep >= width
print("window width",width.decimal(),"minimum spacing",sep.decimal())

# Start at four positive masses. Tilt them with two negative vacancy weights.
p, q = field(".115"), field(".345")
data = {p:(K,-L),q:(K,-L),half-a:(field(0),-e)}
for t, coeff in list(data.items()):
    data[-t+1] = coeff
data[half] = (field(0), e)
assert sum(x for x,y in data.values()) == r4
assert sum(y for x,y in data.values()) == -1
knots = sorted([*data, *[mod1(t+L) for t in data]])
m0 = m1 = field(0)
for x,y in zip(knots, knots[1:]+[knots[0]+1]):
    assert y-x > field(".0009")
    sub = [b for t,b in data.items() if mod1((x+y)/2-t)<L]
    v = 1+L*r4-sum(b[0] for b in sub)
    u = -L-sum(b[1] for b in sub)
    assert v == K or (v==0 and u>=0)
    m0 += (y-x)*(v-1)*(v-1)
    m1 += (y-x)*2*(v-1)*u
assert theta*m0-r4 == mu4 and theta*m1+1 > field(".016")
print("four-atom level",mu4.decimal(),"tilt derivative",(theta*m1+1).decimal())
