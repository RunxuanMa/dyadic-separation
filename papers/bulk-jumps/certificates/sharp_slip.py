"""Check the exact two-hinge strip in SharpSlip (4)-(5).

Integer coordinates X=4*m*x, Z=2*m*z, L=2*m*d0. Integer arithmetic
in Q(sqrt(3)) suffices by rational parametrization of the unit circle.
The lower edge is truncated inside the hole in the mathematical proof.
"""
from itertools import product


def state(X, Z, L):
    if Z > L-4 or abs(X) > 6*L+(L-Z):
        return 'o'
    if abs(X) <= L-Z:
        return 'm'
    return 'l' if X < 0 else 'r'


def displacement(state, t):
    # All coordinates in units of 1/(t^2+1), D'=4/(t^2+1).
    return {'o': (0,0), 'l': (2,4), 'r': (-2,4), 'm': (0,4+2*t)}[state]


def nonnegative(x, y):
    # x + y*sqrt(3)
    if y < 0:
        return x >= 0 and x*x >= 3*y*y
    return x >= 0 or 3*y*y >= x*x


def run():
    pairs = set()
    total, rows = 0, 0
    for L, first, phase in product(range(6, 37), range(2), range(4)):
        for j, Z in enumerate(range(L+5+first, -L, -2)):
            states = [state(X,Z,L) for X in range(-10*L+phase-2*(j%2),
                                                  10*L+5,4)]
            for X, p, q in zip(range(-10*L+phase-2*(j%2),10*L+5,4),
                               states, states[1:]):
                pairs.add((4,p,q))
                if Z-2 >= -L:
                    for step in (-2,2):
                        pairs.add((step, p, state(X+step,Z-2,L)))
                total += 1
            if 0 < Z <= L-4:
                xs = range(-10*L+phase-2*(j%2),10*L+5,4)
                seg = [s for x,s in zip(xs,states) if abs(x) <= 4*L]
                assert (seg[0], seg[-1]) == ('l','r')
                assert sum(x!=y for x,y in zip(seg,seg[1:])) == 2
                assert 'm' in seg
                rows += 1
    for step, p, q in sorted(pairs):
        if step != 4:
            assert (p,q) not in [('m','l'),('m','r'),('l','r'),('r','l')]
        for t in (2,3,6,17,12345,10**9):
            xp,yp = displacement(p,t)
            xq,yq = displacement(q,t)
            dx,dy = xq-xp, yq-yp
            den = t*t+1
            # Squared length minus one, times den^2.
            a = dx*dx+dy*dy+den*step*dx//2
            b = den*dy if step != 4 else 0
            assert nonnegative(a,b)
            if step == 4 and 'o' not in (p,q):
                assert a == b == 0
    print(f"strip_steps={total} intact_rows={rows} neighboring_states={len(pairs)}")


if __name__ == '__main__':
    run()
