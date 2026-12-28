"""Exact quartic identities and address tests of ZeroDimension.

All polynomial identities use five exact samples for degree at most four.
Only the Python standard library is required.
"""

from two_limits import Q, F, d, s

assert __debug__


def bernoulli(x):
    return x*(x-1)*(x-F(1, 2))


def polynomial(coeff, x):
    y = Q()
    for c in coeff:
        y = (y+c)*x
    return y


def identities():
    table = [
        (s/3, 2, (s/36, F(1, 6)-s/18, -F(1, 4)+s/9, F(1, 12)-s/12)),
        (d, 4, (d*d*d/4, -F(19, 2)+11*s/2, F(7, 4)-s, F(5, 4)-3*s/4))
    ]
    for p, b, coeff in table:
        assert (b-d)*p == 1
        for j in (0, 1):
            for n in range(5):
                x = Q(n)
                difference = polynomial(coeff, x+d-j)-polynomial(coeff, x)
                assert sum(bernoulli(p*(x+i)) for i in range(b-j)) == (
                    p*p*bernoulli(x)+difference)
    # Check the top coefficients after a digit substitution by
    # third and fourth forward differences at the origin.
    a_inf = d/4/(1-d*d)
    b_3 = table[1][2][1]
    assert a_inf == d*d*a_inf+d/4
    assert 4*d*d*a_inf+d == d/(1-d*d)
    count = 0
    for a in range(4):
        for A, B in ((Q(), Q()), (Q(2, 1), Q(7, -2)), (a_inf, Q(-5, 3))):
            def form(t):
                z = d*(t+a)
                old = polynomial([A, B, Q(7), Q(9)], z)
                inc = polynomial(table[1][2], t)
                inc += sum(bernoulli(d*(t+j)) for j in range(a))
                return (old+inc)/(d*d)
            vals = [form(Q(t)) for t in range(5)]
            for _ in range(3):
                vals = [y-x for x, y in zip(vals, vals[1:])]
            fourth = (vals[1]-vals[0])/24
            third = (vals[0]-36*fourth)/6
            assert fourth == d*d*A+d/4
            assert third == d*B+4*d*d*A*a+b_3/(d*d)+d*a
            count += 1
    return count


def addresses():
    assert (1-d)/d == 3-d
    assert d*(3+(1-d)) == 1 and d*(2+(1-d)) == 1-d
    # The automaton recognizes precisely the greedy cylinders.
    def legal(word):
        short = False
        for digit in word:
            if digit == 3 and short:
                return False
            short = digit == 3 or (digit == 2 and short)
        return True

    def visit(word, short):
        if len(word) == 10:
            assert legal(reversed(word))
            return 1
        return sum(visit(word+(a,), a == 3 or (a == 2 and short))
                   for a in range(4-int(short)))
    return visit((), False)


if __name__ == "__main__":
    print("4 return identities,", identities(), "top-coefficient tests,",
          addresses(), "reversed words")
