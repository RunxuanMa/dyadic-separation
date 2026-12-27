"""D=11. Signed perturbation, disjoint-triple test, and score constants."""
from signed import s, field, mod1
from itertools import combinations, product

assert __debug__
z = (5+s)/11
L = 1-z
e = 1-2*L
K = 1/e
d = 2-5*L
r2 = 2*K
theta = 11/(4*s)
c11 = 11*s/128
mu2 = theta*(K-1)-r2
assert 0 < 3*d < L and e > L/2 and L > e
assert theta*L < 1

# Coefficients on one of each pair +/- position.
atoms = {}
for t in [field(".145"), field(".25"), field(".355")]:
    atoms[t] = (K, e-field(".5"))
for t in [z/4, field(".5")-z/4]:
    atoms[t] = (-K, L-e)
for t, coeffs in list(atoms.items()):
    atoms[1-t] = coeffs
assert sum(a for a,b in atoms.values()) == r2
assert sum(b for a,b in atoms.values()) == -1
events = sorted([*atoms, *[mod1(t+L) for t in atoms]])
gaps = [v-u for u,v in zip(events,events[1:]+[events[0]+1])]
assert min(gaps) > field(".007")
avg = slope = mean0 = mean1 = field(0)
for u, gap in zip(events, gaps):
    mid = u+gap/2
    window = [pair for t,pair in atoms.items() if mod1(mid-t) < L]
    v0 = 1+L*r2-sum(a for a,b in window)
    v1 = -L-sum(b for a,b in window)
    assert v0 == K or v0 == 0 and v1 >= 0
    mean0 += v0*gap
    mean1 += v1*gap
    avg += (v0-1)*(v0-1)*gap
    slope += 2*gap*(v0-1)*v1
assert mean0 == 1 and mean1 == 0 and theta*avg-r2 == mu2
assert 1+theta*slope > field(".43")
print("Minimum event gap:", min(gaps).decimal(),
      "mu(0):", mu2.decimal(), "mu'(0):", (1+theta*slope).decimal())

# Check the phase geometry independent of the choice of the folded center.
# u=2*(i-M/2), v=2*(j-k/2). The odd component determines the nearest cost.
def triple(S):
    for A in combinations(S, 3):
        if all(mod1(x-y)>e for x,y in product(A, repeat=2) if x!=y):
            return True
    return False


checked = 0
for u,v in product(range(-7,8), repeat=2):
    if (u-v)%2 == 0:
        continue
    base = 1 if u%2 else 3
    cost = u*u+3*v*v-base
    assert cost == 0 or cost >= 4
    if cost >= 40:
        continue
    x = (u-v)*z/4
    y = field(".5")+(u+v)*z/4
    S = {mod1(a) for a in (x,-x,y,-y)}
    assert len(S) == 4 and not triple(S)
    if cost == 0:
        assert S == {z/4, field(".5")-z/4, field(".5")+z/4, 1-z/4}
    checked += 1

# Costs beyond this list exceed 2.5 * log(1+sqrt(2))/alpha > 2.5.
r0 = (15*theta-mu2)/(1-theta*(L-3*d))
w0 = 4*(1+r0*L+3*(5-r0*d))
assert 0 < d*r0 < 5 and L > 3*d and r2 < r0
assert c11*(field(".40")*(r0-r2)+field(".03")*(w0-4*K)) < field("2.25")
assert r0 < field("40.68") and w0+4 < 102
assert c11*(field(".40")*(field("40.68")-r2)+field(".03")*(102-4*K)) < field("2.28")
assert c11*4*K*field(".00014") > field(".00037")
print("Small offsets:", checked, "other bounds:", r0.decimal(), w0.decimal())
