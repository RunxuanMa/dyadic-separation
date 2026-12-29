"""Integer check of the 120-site exclusion with isolated vacant labels."""
from pathlib import Path
from math import isqrt
from check_j120_moments import (N, LABELS, T, L, R, ONE, Z, fixed,
                                constraints, edge, score, certificate, project)

H = fixed(28, 100)


def region(i):
    j = LABELS[i][0]
    if j in (1, 18):
        return fixed(47, 100), fixed(-13 if j == 1 else 13, 100)
    if j in (0, 19):
        return fixed(435, 1000), Z
    return fixed(35, 100), Z


def radius(i):
    r, d = region(i)
    return r+(d if d.l >= 0 else -d)


def max_move(i, j):
    if not edge(i, j):
        return radius(i)+radius(j)
    return H+max(radius(i), radius(j), key=lambda a: a.r)


def table(tri):
    for key, f in constraints(tri):
        if key[0] == 0:
            i = key[1]
            r, d = region(i)
            f[()] = (r*r-d*d)/(R*R)
            f[2*i,] = 2*d/R
        yield key, f
        if key[0] == 3:
            g = {(): ONE}
            for i in key[1:]:
                x = radius(i)
                w = ONE/(x*x-H*H)
                g[()] += H*H*w
                for j in (2*i, 2*i+1):
                    g[j, j] = -w*R*R
            yield (4,)+key[1:], g


def geometric_check():
    # Independent outward cover in units 1/G. Each midpoint below
    # approximates P_i with Euclidean error strictly less than 6/G.
    g = 10**15
    length = 9643426471697023
    assert L.l*g == L.r*g == length*T
    assert H.l == H.r == 28*T//100
    a = isqrt(3*g*g)
    centers = [(length//2+(2*i-19)*g//4, length//2+(2*j-11)*a//4)
               for i, j in LABELS]
    cover = 5*g//8

    def check(i):
        if i is None:
            points = centers
            radius_test = cover-6
            stack = [(0, 0, 10*g)]
        else:
            x0, y0 = centers[i]
            r, d = region(i)
            assert r.l == r.r and d.l == d.r
            assert r.r*g % T == 0 and d.r*g % T == 0
            shifted = x0+d.r*g//T
            inner = r.r*g//T-6
            points = [centers[j] for j in range(N) if edge(i, j)]
            radius_test = 72*g//100-6
            stack = [(x0-g, y0-g, 2*g)]
        count = 0
        while stack:
            x, y, w = stack.pop()
            count += 1
            if x > length or x+w < 0 or y > length or y+w < 0:
                continue

            def far(u, v):
                return max(u-x, x+w-u)**2+max(v-y, y+w-v)**2

            if i is not None:
                if (max(x-x0, x0-x-w, 0)**2+max(y-y0, y0-y-w, 0)**2
                        > (cover+6)**2):
                    continue
                if far(shifted, y0) < inner**2:
                    continue
            if any(far(u, v) < radius_test**2 for u, v in points):
                continue
            assert w > g//10**6
            side = (w+1)//2
            for xx in (x, x+w-side):
                for yy in (y, y+w-side):
                    stack.append((xx, yy, side))
        return count

    print("geometric cover", check(None), "local boxes", sum(check(i) for i in range(N)))


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    geometric_check()
    path = Path(__file__).with_name("j120_neighbors.txt")
    rows = (list(map(int, line.split())) for line in path.read_text().splitlines())
    out = score(max_move, fixed(19, 10))
    certificate(rows, out, table, (929, 3036))
    sums = project(out)
    constant = sums.pop(())
    error = 0
    b = [(radius(i)/R).r for i in range(N)]
    assert b == b[::-1]
    for m, a in sums.items():
        cost = a.size()
        for j in m:
            cost = -((-cost*b[j//2])//T)
        error += cost
    upper = -((-(constant.r+error)*10**6)//L.l)
    print("constant, error times", T, constant.r, error)
    print("upper times 10^6", upper)
    assert constant.r*1000 < 39140714*T and error*1000 < 596*T
    assert upper < 4058860000


if __name__ == "__main__":
    main()
