"""Checks signs, constants and the scalar inequality in CentralCut.
It does not assume a model for the contact network.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re


def check_cycles():
    cases = 0
    for n in range(1, 65):
        for r in range(n+1):
            a = [1]*r + [-1]*(n-r)
            # coefficient of u at every site in sum epsilon*Delta u,
            # lower start at (0,0), record row and half-column index.
            def add(c, site, weight):
                c[site] = c.get(site, 0)+weight
                if c[site] == 0:
                    del c[site]
            got = {}
            for offset in range(n):
                x = 0
                for i, e in enumerate(a[offset:] + a[:offset]):
                    add(got, (i, x), -e)
                    x += e
                    add(got, (i+1, x), e)
            want = {}
            add(want, (0, 0), n-2*r)
            add(want, (n, 2*r-n), 2*r-n)
            for i in range(1, n):
                add(want, (i, 2*min(i, r)-i), 2)
                add(want, (i, 2*max(0, i-(n-r))-i), -2)
            assert got == want
            cases += 1
    return cases


def check_paths():
    # Exact scalar envelope for arbitrary choices of lateral displacement
    # on event rows. The best possible span is 1-|u_first|-|u_last|.
    cases = 0
    for n in range(1, 6):
        for w in product(range(-3, 4), repeat=n):
            t = sum(abs(y-x) for x, y in zip(w, w[1:]))
            span = 6-abs(w[0])-abs(w[-1])
            a_max = span-t
            if a_max <= 0:
                continue
            for a in range(1, a_max+1):
                h_max = min(n*a, span+t)
                assert h_max+a+2*abs(w[0])+2*abs(w[-1]) <= 12
                assert sum(-(1 if x >= y else -1)*(y-x)
                           for x, y in zip(w, w[1:])) == t
                cases += 1
    return cases


def check_inverse():
    f = lambda x: x/(2-x)**2
    for i in range(1, 401):
        p = F(i, 401)
        q = p/(2*(1-p)**2)
        assert f(2*p) == q
        assert 1 + 8*q == (2/(1-p)-1)**2
        assert f(2*p-F(1, 401)) < q < f(2*p+F(1, 401))
        for j in (0, 1, i//2, 399, 400):
            z = F(2*j, 401)
            assert f(z) >= q + (2+2*p)/(2-2*p)**3 * (z-2*p)
    # Cauchy pressure and drop bound on arbitrary short lists.
    for n in range(1, 6):
        for steps in product([F(i, 6) for i in range(1, 7)], repeat=n):
            h, a = sum(steps), max(steps)
            assert h/a**2 <= sum(1/d for d in steps)
            if h + a <= 2:
                assert f(h) <= h/a**2


def check_links():
    file = Path(__file__).resolve().parents[1]/'proofs'/'CentralCut.md'
    doc = file.read_text()
    assert doc.count('$$') % 2 == doc.count('$') % 2 == 0
    for link in re.findall(r'\]\(([^)]+)\)', doc):
        assert (file.parent/link).is_file(), link


if __name__ == '__main__':
    print('cycles', check_cycles(), 'event lists', check_paths())
    check_inverse()
    check_links()
    print('exact bounds and links OK')
