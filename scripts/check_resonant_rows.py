"""Finite checks for ResonantCores.md, RowPhase.md, ZigzagTest.md and BentRows.md.

Run python3 -I scripts/check_resonant_rows.py. All calculations use rational
intervals or integers. The samples do not prove asymptotic estimates, global
optimality or the existence of a jump.
"""
from fractions import Fraction as F
from itertools import accumulate, product
from pathlib import Path
from runpy import run_path

surface = run_path(str(Path(__file__).with_name("check_surface_exchange.py")))
root = surface["root"]
bounds = surface["bounds"]
log_positive = surface["log_positive"]
check = surface["check"]
alpha = root(3)/2
seeds = {1: (1, 0), 6: (3, 1), 9: (3, 0), 13: (5, 2),
         22: (5, 1), 25: (5, 0), 33: (9, 4), 37: (7, 2)}


def constants():
    a = log_positive(1+root(2))
    u = (root(2)+a)/6
    mean = (2+root(2)+5*a)/15
    mid = ((5*root(5)+1)/8+log_positive(2+root(5))/2
           + log_positive((1+root(5))/2))/6-u
    wall = 5*mean/4-u
    q = 2*(mean-u-mid)
    check("q0", q, ".134286850133", ".134286850134")
    check("B minus D_*", wall-mid, ".19749478335", ".19749478337")
    check("beta=59/5 score margin", F(59, 20)*q/2-(wall-mid),
          ".00057", ".00058")
    check("D=37 comparison term", 37/(2*root(3))*q/8, ".179", ".184")
    assert (F(5, 4)*q/2-(wall-mid)).hi < 0
    assert (F(41, 4)-alpha*F(59, 5)).lo > F(".03")
    assert (F(22, 4)-5*alpha).lo > 1
    e = 1+1/(2*alpha)-150*(1-alpha)/alpha
    check("J=150 limit of L", -root(alpha)*e/2, "10.06", "10.07")
    # RowPhase §2.2. Use pi>3 and exp(x)>1+x+x^2/2 for x>0.
    assert 6*alpha.lo > 5
    assert 2*(1+alpha.hi)/(1+5+F(25, 2)) < F(1, 2)


def bent_rows():
    def asinh(a):
        return log_positive(a+root(a*a+1))

    def rectangle(a, b):
        if not a:
            return bounds(0)
        return (a*b*root(a*a+b*b)+(a**3*asinh(b/a)+b**3*asinh(a/b))/2)/3

    for x, low, high in [(F(1, 2), ".1719", ".1720"), (F(1, 4), ".2006", ".2007")]:
        p = sum(rectangle(a, F(1))-2*rectangle(a, F(1, 2))
                for a in [F(1, 2)-x, F(1, 2)+x])
        check("P_* at x="+str(x), p, low, high)
    assert asinh(F(5, 3)).lo > F("1.2")
    assert F(".2006") > F(".1719")+F(".11")/4
    b, lam = F("10.69"), F(".001")
    assert (37/(2*root(3))).hi < b and (13/(2*root(3))).hi < 4
    assert F("1.2")/(2*b)-F(".1")/4 > F(".031")
    v = F(".06715")/4+lam-F(".1719")/b
    assert 0 < v < F(".11")/(4*b)
    margin = 2*lam**2/F(".062")+b*v**2/F(".11")-4*lam/b
    assert margin < -F(".00005")
    print("Bent row upper bound < -0.00005 before the vanishing error.")


def sieve():
    residues = {(x*x-3*k*k) % 12 for x in range(1, 12, 2) for k in range(12)}
    assert residues == {1, 6, 9, 10}
    keep = {d for d in range(1, 41) if d % 12 in residues}
    for p in (5, 7, 17):
        assert 3 not in {i*i % p for i in range(p)}
        keep = {d for d in keep if d % p or d % (p*p) == 0}
    mod27 = {(x*x-3*k*k) % 27 for x in range(27) for k in range(27)}
    assert 18 not in mod27
    assert {d for d in keep if d % 27 in mod27} == set(seeds)
    print("Sieve through 40 passed:", sorted(seeds))


def zigzag(m, k, d, beta):
    """Check both complementary folds via the worst-case projected gaps."""
    s = beta/(k*k)
    u = root(1-s*s)
    h = root(1-d*d)
    a = d+m*s*s/(1+u)  # d' = d + m(1-u)
    b = root(1-a*a)    # h'
    w = k*m*s*s/(1+u)*(a+d)/(h+b)
    assert a.hi < F(1, 2)
    assert w.lo > F(6, 5)*s
    assert (u-a).lo > 0 and (b-s).lo > 0
    assert ((u-a)*(u-a)+(b-s)*(b-s)).lo > 1+F(2, k*k)
    assert (2*u-a).lo > 1 and (2*b-s).lo > 1
    # Allocate half the surplus uniformly and keep half in the central gap.
    # Increase the horizontal step, keeping the anchored ends fixed.
    rise = (w-s)/(2*k)
    step = u+rise/(20*m)
    shift = a-rise/20
    assert shift.lo > 0
    assert (step*step+s*s).lo > 1
    assert (shift*shift+(b+rise)*(b+rise)).lo > 1
    assert (step-shift).lo > (u-a).hi and (2*step-shift).lo > 1
    assert ((step-shift)*(step-shift)+(b+rise-s)*(b+rise-s)).lo > 1


def pell():
    for D, (x, k) in {**seeds, 49: (7, 0)}.items():
        assert x*x-3*k*k == D and x % 2 == 1
        for r in range(1, 5):
            x, k = 7*x+12*k, 4*x+7*k
            assert x*x-3*k*k == D and x % 2 == 1
            m = (x-1)//2
            assert m < k
            d = (k*root(1+k*k-m*m)-m)/(1+k*k)
            assert 0 < d.lo <= d.hi < F(1, 2)
            if D == 1:
                assert k % 2 == 0 and d.lo > F(11, 32)
                if k > 150:
                    gaps = {2*j for j in range(1, 151)}
                    assert 1 not in gaps and max(gaps) < k+150
                    assert not any(j+1 in gaps for j in gaps)
            if r >= 2 and D in (22, 25, 33, 37, 49):
                zigzag(m, k, d, F(59, 5) if D == 49 else F(5))
    print("36 Pell samples passed (iterations 1 to 4), plus 15 strict folds (2 to 4).")


def phase():
    """Sample the row kernel and both sides of the interval-count identity."""
    m = 9
    y = list(accumulate([1, F(3, 2), F(5, 4), 1, 2], initial=0))
    n = len(y)
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    zero = bounds(0)
    for d in (F(1, 3), F(1, 2)):
        assert y[-1] < m+d
        D = {}
        for i, j in pairs:
            v = y[j]-y[i]
            D[i, j] = sum((m+1-abs(r))*(root((r+d)**2+v*v)-root(r*r+v*v))
                          for r in range(-m, m+1))
        C = {(i, j): D[i, j]-D.get((i-1, j), zero)-D.get((i, j+1), zero)
             + D.get((i-1, j+1), zero) for i, j in pairs}
        assert all(v.lo > 0 for v in C.values())
        best = sum(D[i, j] for i, j in pairs if (j-i) % 2)
        for bits in product((0, 1), repeat=n):
            gain = sum((D[i, j] for i, j in pairs if bits[i] != bits[j]), zero)
            via_counts = zero
            for i, j in pairs:
                ones = sum(bits[i:j+1])
                via_counts += C[i, j]*ones*(j-i+1-ones)
            assert (gain-via_counts).lo <= 0 <= (gain-via_counts).hi
            if any(bits[i] == bits[i+1] for i in range(n-1)):
                assert gain.hi < best.lo
    print("128 binary row patterns passed the kernel and score comparisons.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    constants()
    bent_rows()
    sieve()
    pell()
    phase()
