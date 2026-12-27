"""One-vacancy sector inequality, two different coordinate systems.

Boxes are closed throughout, with unit 1/S in each coordinate.
All estimates use integers including the elementary square root tests.
"""
assert __debug__
S = 10**7
CASES = [
    # 1000 times R, long edge excess cap, slope, break, tangent coefficient
    (314, 628, 425, 162, 320),
    (375, 450, 305, 375, 240),
]


def radius_check(r, cap, k, cut, v):
    assert r < 430 and cap < 730 and cut <= cap
    for t in (cut, cap):
        # sqrt(3) f(t/1000) >= (k/1000)(cut/1000).
        a = 1000+t
        assert 3*a*a*(4*10**6-a*a) > (3*10**6 + 4*k*cut)**2
    assert cut >= 50
    # k - |3/4-v-k| > (8v/3+1/sqrt(3))/20
    assert 20*(k-abs(750-v-k)) > (8*v+2)//3+578


def sqmax(l, h):
    return max(-l, h)**2


def sqmin(l, h):
    return max(0, l, -h)**2


def prod(l, h, r, t):
    return min(l*r, l*t, h*r, h*t)


def check(args, cartesian):
    r, _, k, cut, v = args
    R = r*S//1000
    H = cut*S//1000

    def g(t):
        return k*min(H, max(t, 0))

    def projections(low, high):
        # a is (x - sqrt(3)y)/2, b is x. c,d describe the second end.
        a, b, c, d = low
        A, B, C, D = high
        for i in (0, 2):
            p, q = low[i:i+2]
            P, Q = high[i:i+2]
            lo = sqmin(p, P) + sqmin(q, Q) + sqmin(p-Q, P-q)
            if 2*lo > 3*R*R:
                return True
        if max(*map(abs, low+high), B-a, A-b, D-c, C-d) <= S//20:
            return True
        if 3*(S+A+C)**2 + sqmax(2*b-A-2*D+c, 2*B-a-2*d+C) < 3*S*S:
            return True
        ray = g(-A)+g(-B)+g(a-B)+g(-C)+g(-D)+g(c-D)
        linear = (750-v)*(b+d)+2*v*(a+c)
        cross = prod(a,A,d,D)+prod(c,C,b,B)+prod(-A,-a,c,C)
        return S*(linear+ray)+1000*cross > 0

    def radial(low, high):
        # x,y are radial and sqrt(3) times tangential components.
        # The y axis has the opposite sense at the two ends.
        x, y, z, w = low
        X, Y, Z, W = high
        if 3*sqmin(x,X)+sqmin(y,Y)>3*R*R or 3*sqmin(z,Z)+sqmin(w,W)>3*R*R:
            return True
        if max(map(abs,low+high)) <= S//20:
            return True
        if 3*(2*S+X-y+Z-w)**2+sqmax(3*x+y-3*Z-W,3*X+Y-3*z-w)<12*S*S:
            return True
        # Twice each ray charge, avoiding half-integer division.
        def gg(t):
            return k*min(2*H, max(t,0))
        twice = gg(y-X)+gg(-Y-X)+gg(-2*X)+gg(w-Z)+gg(-W-Z)+gg(-2*Z)
        # Evaluate the multiaffine polynomial at all corners.
        for a in (x,X):
            for b in (y,Y):
                for c in (z,Z):
                    for d in (w,W):
                        lin = 750*(a+c)-v*(b+d)
                        q = 3*a*c-b*d-a*d-b*c
                        if S*(lin+twice//2)+250*q <= 0:
                            return False
        return True

    ends = (R,2*R,R,2*R) if cartesian else (R,R,R,R)
    good = radial if cartesian else projections
    count = depth = 0
    stack = [(tuple(-t for t in ends), ends, 0)]
    while stack:
        low, high, n = stack.pop()
        depth = max(n, depth)
        count += 1
        if good(low,high):
            continue
        i = max(range(4), key=lambda j:high[j]-low[j])
        t = (low[i]+high[i])//2
        assert low[i] < t < high[i], (low, high)
        stack.append((low, high[:i]+(t,)+high[i+1:], n+1))
        stack.append((low[:i]+(t,)+low[i+1:], high, n+1))
    print(r, good.__name__, "boxes", count, "maximum depth", depth, flush=True)


if __name__ == "__main__":
    for case in CASES:
        radius_check(*case)
        for alt in (False, True):
            check(case, alt)
