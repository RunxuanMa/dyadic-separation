"""An exact 168 by 97 table. Run with Python 3, standard library."""
from fractions import Fraction as Q
from collections import Counter


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def waves(w, n, seeds):
    return [[max([Q(0)]+[value for t, x, value in seeds if abs(i-x) <= j-t])
             for i in range(w+1)] for j in range(n)]


def table():
    h, d, f = map(Q, ('0.5374600811058877', '0.1102849073573921',
                      '0.4721359549995794'))
    one = Q(1)
    # t, x, value. The small fold has left and right endpoints equal to one.
    inner = waves(16, 5, [(0, 0, one), (0, 16, one), (0, 4, f),
                            (0, 6, f/2), (1, 7, f), (2, 8, one)])
    valley = waves(32, 8, [(0, 0, one), (0, 32, one), (0, 16, d)])
    valley.extend([[one]*8+[d+(1-d)*v for v in row]+[one]*8
                   for row in inner])
    two = waves(52, 13, [(0, x, one) for x in (0, 26, 52)])
    end = [u[:-1]+v for u, v in zip(two, valley)]
    rows = waves(168, 84, [(0, 0, one), (0, 168, h)])
    rows.extend([[one]*84+[h+(1-h)*v for v in row] for row in end])
    expected = ([1+h*h]*84 + [(1-h)**2*(6+2*d*d)]*8
                + [(1-h)**2*(4+(1-d)**2*(2+5*f*f/2))]*2
                + [(1-h)**2*(4+(1-d)**2*(2+2*(1-f)**2))]*3)
    return rows, expected


def verify():
    rows, expected = table()
    w, n = 168, 97
    check(w*w == 3*n*n-3 and len(rows) == n, 'dimensions')
    counts = Counter()
    comparisons = 0
    for j, row in enumerate(rows):
        check(len(row) == w+1 and min(row) >= 0 and max(row) <= 1,
              ('height', j))
        if j:
            for i, x in enumerate(row):
                for y in rows[j-1][max(0, i-1):i+2]:
                    check(x >= y, ('order', j, i))
                    comparisons += 1
        score = sum((a-b)**2 for a, b in zip(row, row[1:]))
        check(score == expected[j], ('phase formula', j))
        check(score > Q('1.28886333878234'), ('lower bound', j))
        counts[score] += 1
    check(sorted(counts.values()) == [2, 3, 8, 84], 'phase counts')
    print('verified', w, n, 'comparisons', comparisons)
    print('lower bound', min(counts)*10**14 // 1, '/', 10**14)


if __name__ == '__main__':
    verify()
