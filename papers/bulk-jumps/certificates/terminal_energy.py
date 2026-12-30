"""Exact checks of TerminalEnergy.md. Use rational (x, sqrt(3)*y) coordinates."""
from fractions import Fraction as F
from itertools import combinations, permutations
from work_routes import dot, near, norm2, scale, sub


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def total(it):
    s = (0, 0)
    for x in it:
        s = add(s, x)
    return s


def key(i, j):
    return min(i, j), max(i, j)


def diff(x, y):
    return {i: sub(x[i], y[i]) for i in x}


def form(w, x, y):
    return sum(r*dot(sub(x[i], x[j]), sub(y[i], y[j]))
               for (i,j), r in w.items())


def forces(w, x, C):
    return {i: total(scale(r, sub(x[a+b-i], x[i]))
                     for (a,b),r in w.items() if i in (a,b)) for i in C}


def eliminate(w0, order):
    """Record the lengths, profits and averaging coefficients independently."""
    w = dict(w0)
    lengths = dict.fromkeys(w, 1)
    beta = merge = 0
    back = []
    for x in order:
        neighbors = [a+b-x for a,b in w if x in (a,b)]
        c = {i: w.pop(key(x,i)) for i in neighbors}
        t = {i: lengths.pop(key(x,i)) for i in neighbors}
        W = sum(c.values())
        back.append((x, {i: c[i]/W for i in c}))
        b = (sum(c[i]*t[i] for i in c)**2 -
             2*sum((c[i]*t[i])**2 for i in c))/W
        if len(neighbors) <= 2:
            assert b <= 0
        beta += b
        for i,j in combinations(neighbors, 2):
            e = key(i,j)
            inc, length = c[i]*c[j]/W, t[i]+t[j]
            old, oldlen = w.get(e,0), lengths.get(e,length)
            w[e], lengths[e] = inc+old, min(oldlen,length)
            merge += old*oldlen**2+inc*length**2-w[e]*lengths[e]**2
    assert sum(w0.values())+beta-merge == sum(w[e]*lengths[e]**2 for e in w)
    return w, back


def lift(start, back):
    ans = dict(start)
    for i, coef in reversed(back):
        ans[i] = total(scale(r, ans[j]) for j, r in coef.items())
    return ans


def triangle(turn, seed):
    u = (F(1-3*turn*turn,1+3*turn*turn), F(2*turn,1+3*turn*turn))
    v = (F(u[0]-3*u[1],2), F(u[0]+u[1],2))
    assert norm2(u) == norm2(v) == norm2(sub(u,v)) == 1
    x = {3*i+j: add(add(scale(i,u),scale(j,v)), (F(seed,13), F(-seed,19)))
         for i in range(3) for j in range(3)}
    C = (1,3,4,5,7)
    w = {(i,j): F(1+(17*i+21*j+seed)%19, 10)
         for i,j in combinations(x,2)
         if (i in C or j in C) and norm2(sub(x[i],x[j])) == 1}
    p = {i: near(a) for i,a in x.items()}
    v = diff(x,p)
    b = forces(w,x,C)
    K, back = eliminate(w, C)
    for order in permutations(C):
        assert eliminate(w, order)[0] == K
    Z = lift({i:p[i] for i in x if i not in C}, back)
    Y = lift({i:x[i] for i in x if i not in C}, back)
    V = diff(Y,Z)
    assert all(norm2(f)==0 for f in forces(w,Z,C).values())
    assert form(w,x,V) == form(K,x,v)
    L = sum(w.values())
    Q = sum(r*(dot(sub(x[i],x[j]),sub(p[i],p[j]))-1)
            for (i,j),r in w.items())
    assert Q == -form(K,x,v)+sum(dot(b[i],sub(v[i],V[i])) for i in C)
    H = form(w,diff(x,Y),diff(x,Y))
    D = form(K,p,p)-L
    assert D == 2*Q-2*sum(dot(b[i],sub(v[i],V[i])) for i in C)+form(w,V,V)-H
    assert D == 2*Q-2*sum(dot(b[i],sub(Z[i],p[i])) for i in C)+form(w,diff(Z,x),diff(Z,x))
    # Attach prescribed endpoints, R_i=|b_i|/omega_i. Completing the square
    # is exact even if a particular R_i is smaller than e_i.
    w2 = w.copy()
    omega = {i:F(i+1,31) for i in C}
    for i in C:
        w2[(i,20+i)] = omega[i]
    g = {i:p[i] for i in x if i not in C}
    g.update({20+i:p[i] for i in C})
    K2, back = eliminate(w2,C)
    Z2 = lift(g,back)
    U = {i:sub(Z2[i],x[i]) for i in x}
    phi = sum(norm2(b[i])/omega[i] for i in C)
    extra = sum(omega[i]*norm2(sub(sub(Z2[i],p[i]),scale(1/omega[i],b[i]))) for i in C)
    assert form(K2,g,g)-L == 2*Q-phi+form(w,U,U)+extra


if __name__ == "__main__":
    for t in [F(0), F(1,12), F(-3,20), F(11,36)]:
        for seed in range(4):
            triangle(t,seed)
    print("16 weighted meshes, 1920 elimination orders, grounded and ungrounded identities OK")
