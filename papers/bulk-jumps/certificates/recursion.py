"""Check the affine subsolution and materialize the first two table substitutions."""
from fractions import Fraction as Q


def check(test, what):
    if not test:
        raise ArithmeticError(what)


h = Q('0.5397240979557582251')
d = Q('0.6913772142543064674')
B = Q('1.2913021019141568998')
a = (1-h)**2


def energy(x):
    return min(1+h*h, a*(5+d*d*(1+x)), a*(6+(1-d)**2))


def make_new(p):
    w, n = len(p[0])-1, len(p)
    l = w+2*n
    z = 6*l+w
    one = Q(1)
    zero = Q(0)
    result = []
    for j in range(z):
        result.append([one]*(j+1)+[zero]*(2*z-2*j-1)+[h]*(j+1))
    for j in range(l):
        block = [one if min(abs(x-c) for c in (0, 2*l, 4*l)) <= j else zero
                 for x in range(4*l)]
        if j < n:
            block += ([one]*(j+1) + [zero]*(2*l-2*j-1)
                      + [d]*j + [d*v for v in p[j]])
        else:
            block += ([one]*(j+1) + [zero]*(2*l-2*j-1)
                      + [one]*(2*(j-n)+1) + [d]*(w-j+2*n))
        check(len(block) == z+1, 'interior width')
        result.append([one]*z+[h+(one-h)*v for v in block])
    return result


def verify():
    check(0 < h < 1 and 0 < d < 1 and a*d*d < 1, 'parameters')
    check(energy(B) > B, 'strict subsolution')
    print('positive margin times 10^21, rounded down', (energy(B)-B)*10**21//1)
    p = [[Q(1), Q(0)]]
    old = Q(1)
    for k in range(1, 3):
        p = make_new(p)
        w, n = len(p[0])-1, len(p)
        check(w*w-3*n*n == -2*4**k, 'Pell relation')
        # Check all comparisons with integer numerators on a common scale.
        scale = (h.denominator*d.denominator)**k
        score = None
        for j, values in enumerate(p):
            row = []
            for x in values:
                check(scale % x.denominator == 0, 'scale')
                row.append(x.numerator*(scale//x.denominator))
            check(len(row) == w+1 and row[0] == scale and min(row) >= 0
                  and max(row) <= scale, 'row bounds')
            if j:
                for i, x in enumerate(row):
                    check(x >= max(prev[max(0,i-1):i+2]), ('cone', j, i))
            e = sum((x-y)**2 for x, y in zip(row, row[1:]))
            score = e if score is None else min(e, score)
            prev = row
        old = energy(old)
        check(score == old*scale*scale, 'energy recurrence')
        print('verified (width, rows)', w, n)


if __name__ == '__main__':
    verify()
