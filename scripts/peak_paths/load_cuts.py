"""Rational tests for LoadCuts. No packing optimum is assumed."""
from fractions import Fraction as F
from random import Random

assert __debug__


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def mul(c, x):
    return tuple(c*a for a in x)


def norm(x):
    return dot(x, x)


def quadratic_rows():
    rng = Random(9182)
    negative = total = 0
    for m in range(1, 13):
        for _ in range(140):
            u, w = ((F(0), *(F(rng.randint(0, 18), 18)
                              for i in range(m)), F(1)) for _ in range(2))
            du, dw = (sub(x[1:], x[:-1]) for x in (u, w))
            A = F(rng.randint(1, 109), 13)
            v = sub(dw, du)
            fee = (norm(du)-1)/2+dot(du, v)
            grad = sub(du[:-1], du[1:])
            assert dot(grad, sub(w[1:-1], u[1:-1])) == dot(du, v)
            assert (norm(dw)-1)/2 == fee+norm(v)/2
            Hu, Hw = mul(A, du), mul(A, dw)
            assert sum(x*(A-x) for x in Hw)+norm(sub(Hw, Hu)) == -2*A*A*fee
            total += 1
            negative += fee < 0
    assert negative > 0
    return total, negative


def work():
    rng = Random(137)
    count = 0
    for k in range(17, 67):
        N = 3*k*k+2*k
        B, A = F(5, 2*N), F(k, 2)
        J, K = (F(1), F(3, 5)), (F(1), F(-3, 5))
        # Make the two reference squares exactly equal.
        E0 = F(1, 2), (F(1, 2)+B*A*norm(K)/2)*F(5, 3)
        theta = N*B*norm(K)/2
        assert norm(E0) == norm(add(E0, mul(B*A, K)))
        for _ in range(50):
            x, h, oldx, oldh = (F(rng.randint(-5, 12), 11)*A for i in range(4))
            d = dot(add(E0, mul(B*h, K)), J)+B*norm(J)*x/2
            Y, Y0 = (add(E0, mul(B, add(mul(a, J), mul(b, K))))
                     for a, b in ((x, h), (oldx, oldh)))
            cost = N*d*x-theta*h*(A-h)
            assert N*(norm(Y)-norm(E0))/(2*B) == cost
            inc = sub(Y, Y0)
            assert N*dot(Y0, inc)/B == cost-N*(norm(Y0)-norm(E0)+norm(inc))/(2*B)
            assert N*norm(inc)/(2*B) == theta*((x-oldx)**2+(h-oldh)**2) + (
                N*B*dot(J, K)*(x-oldx)*(h-oldh))
            count += 1
    return count


def saddle():
    # Two adjacent rows (v,0), (1,v). The two synthetic cuts have
    # costs c v^2, d (1-v)^2. Check the saddle on their tangent game.
    games = comparisons = 0
    for i in range(1, 12):
        for j in range(1, 11):
            c, d = i*i, j*j
            z = F(j, i+j)
            value = c*z*z
            assert value == d*(1-z)**2
            a, b = 2*c*z, -2*d*(1-z)
            for r in range(1, 10):
                price = F(r, 10)*a
                gamma = (price-b)/(a-b)
                assert 0 < gamma < 1
                for v in (F(n, 20) for n in range(21)):
                    v0, v1 = value+(a-price)*(v-z), value+(b-price)*(v-z)
                    assert min(v0, v1) <= value
                    assert gamma*v0+(1-gamma)*v1 == value
                    actual = gamma*c*v*v+(1-gamma)*d*(1-v)**2-price*(v-z)
                    assert actual == value+(gamma*c+(1-gamma)*d)*(v-z)**2
                    comparisons += 1
                games += 1
    return games, comparisons


if __name__ == "__main__":
    print("rows and negative linearized fees", *quadratic_rows())
    print("diagonal comparisons", work())
    print("games and common-cut comparisons", *saddle())
