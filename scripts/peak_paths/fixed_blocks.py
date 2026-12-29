"""Integer checks for FixedBlocks.md. No external packages required."""
from itertools import combinations_with_replacement as chains, product
from random import Random


def cost(u, d):
    return sum((y - x) ** 2 for x, y in zip((0,) + u, u + (d,))) - d*d


def ends():
    n = special = 0
    for d in range(1, 25):
        for b in range(d+1):
            for v, p in product(range(b+1), repeat=2):
                left = cost((b, p), d) - cost((v, p), d)
                right = cost((d-p, d-b), d) - cost((d-p, d-v), d)
                assert left == right == 2*(b-v)*(b+v-p) >= 0
                if left == 0 and b > v:
                    assert v == 0 and p == b
                    special += 1
                n += 1
    print("end comparisons, exceptional equalities:", n, special)


def prefix():
    rng = Random(837652)
    num = changed = 0
    for m in range(3, 13):
        d = 7
        for _ in range(220):
            v = [(0,)*m]*5
            for t in range(8):
                prev = v[-1]
                v.append(tuple(max(prev[i], prev[i-1] if i else 0,
                                   rng.randrange(d+1) if rng.randrange(4) else 0)
                               for i in range(m)))
            v.extend([(d,)*m]*(m+3))
            u = [(v[j+1][1],) + v[j][1:-1] + (v[j-1][-2],)
                 for j in range(1, len(v)-1)]
            x = [v[0] for v in u]
            a = next(t for t in range(len(x)) if x[t])
            for s in range(a, len(x)):
                if x[s] == x[s-1]:
                    continue
                ratio = 4*m*d
                den = ratio**(s-a+2)
                big = 8*m*d*den*den
                new = [z*big for z in x]
                new[a-1] = big//den
                new[a-2] = 1
                for t in range(a, s):
                    new[t] += (big//den)*ratio**(t-a+1)
                old = [tuple(r*big for r in row) for row in u]
                rows = [tuple(max(z, new[t-i] if i <= t else 0)
                              for i, z in enumerate(row))
                        for t, row in enumerate(old)]
                for t, (before, after) in enumerate(zip(old, rows)):
                    if t:
                        assert all(z <= w for z, w in zip(rows[t-1], after))
                        assert all(z <= w for z, w in zip(rows[t-1], after[1:]))
                    if t < s:
                        assert cost(after, d*big) >= cost(before, d*big)
                        if t >= a-2:
                            assert cost(after, d*big) > cost(before, d*big)
                    else:
                        for i, (z, w) in enumerate(zip(before, after)):
                            if z != w:
                                assert t <= s+m-2 and i >= t+1-s
                                assert z == x[t-i]*big
                                assert all(u[t-i+j][j] == x[t-i] for j in range(i+1))
                                changed += 1
                num += 1
    print("prefixes, propagated entries:", num, changed)


def local_price():
    n = last = 0
    d, length = 4, 5
    rows = [v+(d,d) for v in chains(range(d+1), length)]
    for first, second in product(rows, repeat=2):
        for high in product([0,1], repeat=length):
            if any(a and b for a, b in zip(high, high[1:])):
                continue
            ok = True
            for t in range(length):
                cap = min(first[t+1], second[t+1]+d*high[t])
                if not first[t] <= cap <= first[t]+max(0, second[t]-2*first[t]):
                    ok = False
                    break
            if ok:
                assert all(not first[t] or first[t] == second[t+1+high[t]]
                           for t in range(length))
                n += 1
    for x, y in product(range(d), range(d+1)):
        if d-x <= max(0, d+y-2*x):
            assert x <= y
            last += 1
    print("first and last column price tests:", n, last)


def masks():
    # A staircase takes values in 0..d. Use half-integer passage heights.
    n = 5
    d = 5
    seqs = [(0,0)+s+(d,d,d) for s in chains(range(d+1), n)]
    count = free = widths = test = strict = strictwidth = 0
    for x, y in product(seqs, repeat=2):
        if any(a > b for a, b in zip(x, y[2:])):
            continue
        end = len(x)-1
        for mask in range(1 << (n+2)):
            mark = {t for t in range(1, end) if mask & (1 << (t-1))}
            # Use only consequences of the two incidences at distance two.
            if not all(s in mark or s+1 in mark or
                       (s+2 in mark and y[s+1] == x[s-1])
                       for s in range(2, end-1) if x[s] > x[s-1]):
                continue
            if not all(s in mark or s-1 in mark or
                       (s-2 in mark and x[s-2] == y[s])
                       for s in range(2, end-1) if y[s] > y[s-1]):
                continue
            count += 1
            fixed = {0,d}
            for t in mark:
                fixed.update([x[t], x[t-1], y[t], y[t-1]])
            intervals = []
            for t in range(2, end-2):
                if x[t] not in fixed:
                    assert t not in mark and t+1 not in mark and t+2 in mark
                    assert x[t-1] == y[t+1] < x[t] < min(x[t+1], y[t+2])
                    intervals.append((x[t-1], min(x[t+1], y[t+2]), 0, t))
                if y[t] not in fixed:
                    assert t not in mark and t+1 not in mark and t-1 in mark
                    assert max(y[t-1], x[t-2]) < y[t] < y[t+1] == x[t-1]
                    intervals.append((max(y[t-1], x[t-2]), y[t+1], 1, t))
            if not intervals:
                continue
            free += 1
            width = sum(b-a for a,b,_,_ in intervals)
            assert width <= d
            widths = max(widths, width)
            if all((2*x[t+1] > x[t+2]+y[t+2] and
                    x[t+1] == min(x[t+2], y[t+3]) and
                    2*y[t+2] > x[t+1]+x[t-1]) if axis == 0 else
                   (y[t-1] < x[t-2] and 2*x[t-2] < y[t-1]+y[t+1])
                   for a,b,axis,t in intervals):
                strict += 1
                assert width < d
                strictwidth = max(strictwidth, width)
            for r in range(d):
                boxes = [(axis,t) for a,b,axis,t in intervals if a <= r < b]
                assert len(boxes) <= 1
                i = next(t for t,z in enumerate(x) if z > r)
                j = next(t for t,z in enumerate(y) if z > r)
                if boxes:
                    axis, t = boxes[0]
                    if axis == 0:
                        assert t <= i <= t+1 and j == t+2 and j in mark
                    else:
                        assert t <= j <= t+1 and i == t-1 and i in mark
                assert any(t in mark and y[t-1] <= r
                           for t in range(max(1, j-2), j+1))
                test += 1
    print("four-column mark lists, lists with freedom, max width, passages:",
          count, free, (widths, d), test)
    print("lists also passing strict tests, max width:", strict, (strictwidth, d))
    assert strict > 0


def changes():
    # Costs use twice the fee. Take a step 1/3 in unscaled units.
    count = 0
    for a, b, c, z, g, d in product(range(9), repeat=6):
        if not (a < b < min(c, z) and c <= g and max(c, z) <= d):
            continue
        # Row (g,c,z,a), then a row ending in (d,z).
        row = tuple(3*v for v in (g,c,z,a))
        base = cost(row, 24)
        if 2*c <= g+z:
            assert cost((3*g,3*c-1,3*z,3*a),24) > base
        elif c < min(g, d):
            assert cost((3*g,3*c+1,3*z,3*a),24) > base
        if 2*z <= c+a:
            assert cost((3*g,3*c,3*z-1,3*a),24) > base
            assert cost((3*d,3*z-1),24) > cost((3*d,3*z),24)
        count += 1
    print("one-entry comparisons:", count)


if __name__ == "__main__":
    ends()
    prefix()
    local_price()
    changes()
    masks()
