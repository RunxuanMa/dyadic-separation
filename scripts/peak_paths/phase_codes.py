"""Exact return choices for PhaseCodes. No floating point arithmetic."""
from two_limits import F, Q, d, R, rho, w, base, a0, b0, eps, frac, term, induce

assert __debug__
A, B = R - d, R + d
end = base + w
J = 13


def cost(x, j):
    assert Q() < x < 1
    y = frac(x + j*rho)
    g = sum((term(frac(x + i*rho))
             for i in range(min(j, 0), max(j, 0))), Q())
    return (g if j > 0 else -g) + (y-x)*(a0*(y+x) + b0)


def line(l, r, j):
    x, y = (2*l+r)/3, (l+2*r)/3
    a, c = cost(x, j), cost(y, j)
    return 2*a-c, 2*c-a


def cuts():
    pts = [Q(), Q(1), A-eps, A, A+eps, B-eps, B, B+eps]
    for j in range(-J, J+1):
        for v in [Q(), d, 2*d, base, end]:
            pts.append(frac(v - j*rho))
    pts.sort()
    return [v for i, v in enumerate(pts) if i == 0 or pts[i-1] != v]


def main():
    induce()
    assert w == 4*d-1 and base == R*(1-w)
    intervals = cuts()
    count = inner = special = tests = 0
    used = set()
    for l, r in zip(intervals, intervals[1:]):
        mid = (l+r)/2
        if base < mid < end:
            assert base <= l <= r <= end
            inner += 1
            continue
        if min(abs_q(mid-A), abs_q(mid-B)) < eps:
            t = A if mid < R else B
            j = (-8 if t == A else -7) if mid < t else (7 if t == A else 8)
            target = B if mid < t else A
            assert frac(t+j*rho) == base+w*target
            assert abs_q(l-t) <= eps and abs_q(r-t) <= eps
            assert frac(mid+j*rho) == base+w*target+mid-t
            for u, v in zip((l, r), line(l, r, j)):
                assert v <= -27*abs_q(u-t)
                assert base < base+w*target+u-t < end
            special += 1
            continue
        live = [(l, r)]
        for j in range(-J, J+1):
            if not (base < frac(mid+j*rho) < end):
                continue
            x, y = line(l, r, j)
            x, y = x + F(1, 50), y + F(1, 50)
            tests += 1
            if max(x, y) < 0:
                live = []
                used.add(j)
                break
            if min(x, y) >= 0:
                continue
            z = l-(r-l)*x/(y-x)
            assert l <= z <= r
            used.add(j)
            # Keep exactly the part where the cost is >= -1/50.
            live = [(max(a,z), b) if y > x else (a, min(b,z)) for a, b in live]
            live = [(a, b) for a, b in live if a <= b]
            if not live:
                break
        assert not live, (l, r, live)
        count += 1
    print("Cells with strict savings, in the base, at ties:", count, inner, special)
    print("Tests:", tests, "Return indices used:", sorted(used))


def abs_q(x):
    return max(x, -x)


if __name__ == "__main__":
    main()
