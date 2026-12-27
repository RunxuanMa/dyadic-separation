"""Exact check of the 64-step construction in proofs/TableThreshold.md.

No floating point and no dependencies. Run with Python 3.10 or newer.
"""
from fractions import Fraction as Q
from collections import Counter


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def make_table():
    scale = 10**11
    h, d, f = 53674779702, 3353130759, 29249581323
    one = scale**2
    rows = []
    for j in range(32):
        rows.append([one] * (j+1) + [0]*(63-2*j) + [h*scale]*(j+1))
    for l in range(5):
        # Build two simple valleys and a third with distinct nested levels.
        gap = 9-2*l
        first = ([scale]*(l+1) + [0]*gap + [scale]*(2*l+1)
                 + [0]*gap + [scale]*(l+1))
        half = ([0]*(5-2*l) + [d]*(l+1) if l<3 else
                ([d, d, f] if l==3 else [f, scale]))
        third = [scale]*(l+1) + half + half[-2::-1] + [scale]*(l+1)
        z = first + third[1:]
        # Independent radius-based specification.
        for i in range(33):
            expected = max(
                scale * (min(abs(i-p) for p in (0, 10, 20, 32)) <= l),
                d * (abs(i-26) <= l),
                f * (abs(i-26) <= l-3),
                scale * (l == 4 and i == 26))
            check(z[i] == expected, ('valley', l, i))
        rows.append([one]*32 + [h*scale + (scale-h)*v for v in z])
    return rows, one, Q(h, scale), Q(d, scale), Q(f, scale)


def verify():
    rows, one, h, d, f = make_table()
    w, n = len(rows[0])-1, len(rows)
    check((w, n) == (64, 37) and w*w < 3*n*n, 'dimensions')
    for j, row in enumerate(rows):
        check(len(row) == w+1 and 0 <= min(row) <= max(row) <= one, ('bounds', j))
    count = 0
    for j in range(n-1):
        for i in range(w+1):
            for k in range(max(i-1, 0), min(i+2, w+1)):
                check(rows[j+1][i] >= rows[j][k], ('order', j, i, k))
                count += 1
    energies = [Q(sum((a-b)**2 for a,b in zip(row, row[1:])), one**2)
                for row in rows]
    predicted = ([1+h*h]*32 + [(1-h)**2*(6+2*d*d)]*3
                 + [(1-h)**2*(4+2*(1-d)**2+2*(f-d)**2),
                    (1-h)**2*(4+4*(1-f)**2)])
    check(energies == predicted, 'row list')
    check(min(energies) > Q('1.2880981976'), 'threshold')
    # Check the old algebraic lower bound is strictly smaller.
    z = 6-5*Q('0.5367')
    check(z > 0 and z*z < 11 and 1+Q('0.5367')**2 < Q('1.2880981976'), 'old')
    print(f'{w} steps, {n} rows, {count} adjacent-row comparisons')
    for e, c in Counter(energies).items():
        print(c, 'rows with energy', e)
    print('minimum exceeds 1.2880981976 by', min(energies)-Q('1.2880981976'))


if __name__ == '__main__':
    verify()
