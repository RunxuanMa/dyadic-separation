"""Exact checks for papers/square/MovingFront.md.

Run python3 -I scripts/check_moving_front.py. Only the standard library is
used. The uniform estimates assume the geometric identities and the
combinatorial proof in the note. The finite tests also exercise both directly.
"""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

root = run_path(str(Path(__file__).with_name("check_surface_exchange.py")))["root"]
BETA = F(9, 4)
K = 10**6


def fronts():
    """Test (2)-(4), the wrap exceptions and the cyclic average in (6)."""
    cases = worst = 0
    for ncols in range(2, 45):
        for start in (0, 1):
            counts = [[0]*ncols for _ in range(ncols+1)]
            for p in range(ncols):
                cases += 1
                low = [False]*ncols  # flags for raised points in the lower row
                c = [0]*ncols
                exceptions = 0
                for j in range(ncols):
                    phase = (start+j) % 2
                    direction = 2*phase-1
                    high = [flag or low[(i-direction) % ncols]
                            for i, flag in enumerate(low)]
                    if j == 0:
                        high[p] = True
                    assert sum(high) == j+1
                    d = [0]
                    for i in range(1, ncols):
                        d.append(d[-1]+(high[i] != high[i-1]))
                    assert d[-1] <= 2
                    ordinary = c[-1] == d[-1] == 2
                    exceptions += not ordinary
                    for i in range(ncols):
                        counts[j+1][i] += high[i]
                        for nu in (i, i+direction):
                            if 0 <= nu < ncols:
                                assert low[i] <= high[nu]
                                if ordinary and low[i] == high[nu]:
                                    assert c[i] == d[nu]
                                    # Signed coefficient of q in x_upper-x_lower.
                                    move = (1-phase)*d[-1]-d[nu]-phase*c[-1]+c[i]
                                    assert move == -2*direction
                    low, c = high, d
                assert exceptions <= 6
                worst = max(worst, exceptions)
            assert all(row == [j]*ncols for j, row in enumerate(counts))
    print(f"{cases} cyclic fronts passed (N=2..44, all starts and phases).")
    print(f"Largest observed number of exceptional gaps: {worst} <= 6.")


def uniform():
    """Check sufficient bounds for every k >= K, D >= 22 and .49 <= d < .5.

    Lengths here are in the enlarged square. For ANY rational or real
    0 < theta <= 1, redistribute theta*q from the central gap uniformly
    and increase each horizontal step by theta*q/(10*k*m).
    """
    half, dlo = F(1, 2), F(".49")
    hmin, hmax = F(".866"), F(".872")
    assert hmin**2 < F(3, 4) < F(".867")**2
    assert 1-dlo*dlo < hmax**2
    # N/k = h+(1-d)/k. In particular the active block fits.
    assert hmax+(1-dlo)/K < 1
    # Bound D/(k^2 eta) using (m+1/2)/k = h+eta/k.
    inv = F(1, K)
    ratio = 4*(hmax+(half-dlo)*inv+F(".867"))*(inv+1/(2*hmin))
    qcoef = F("2.532")  # upper bound on k^2 q
    assert BETA**2/(1+root(1-(BETA*inv)**2).lo) < qcoef
    assert 22/ratio > 2*qcoef  # d' < 1/2
    qmax, smax = qcoef*inv**2, BETA*inv
    q_over_s = qcoef*inv/BETA
    assert dlo-4*qmax > 0

    # N(h-h')/s >= (N/k) beta d/h, so A >= .09*s.
    amin = F(".09")
    assert hmin*BETA*dlo/hmax-1 > amin
    # Each exceptional G-h' = 6q(d-4q+d')/(G+h') <= 3.5q.
    assert 6/(2*hmin) < F(7, 2)
    assert amin > (6*F(7, 2)+1)*q_over_s  # w-s > q

    # Put r = theta*q/k. Endpoint shifts <= r/10, horizontal gap
    # reductions <= r/5. A turn had (1-q)^2+s^2 = 1 before stretching.
    rmax = qmax*inv
    assert rmax/10 < dlo and 2*(1-qmax) > 1
    assert 2*hmin-smax > 1  # distant rows
    assert 1+dlo-4*qmax-rmax/5 > 1  # distant columns in adjacent rows
    # Ordinary low -> high: (d-4q)^2+(h'+s)^2-1 >= 2h's-6q.
    assert 2*hmin > 6*q_over_s
    # For all near pairs take lower bounds x in {d,d',d-4q},
    # y >= hmin with x^2+y^2 >= 1 before the redistribution.
    # (x-r/5)^2+(y+r)^2-(x^2+y^2) >= 2r(hmin-1/10) > 0.
    assert dlo-4*qmax-rmax/5 > 0 and hmin-half/5 > 0

    # In k/4 <= j <= k/3, tau >= 1/2-k/(4N); the strip contains
    # >= k/12-1 rows, with >= k/3 unmatched rows for each.
    assert half-1/(4*hmin) >= F(1, 6)
    assert F(1, 12)-inv >= (1+inv)/14
    assert F(1, 3) >= (1+inv)/4
    assert 14*6*16 == 1344
    # In (6) the exact exception error is (prefix_count-chi*total_count)
    # times (G_exception-h'). Its magnitude is <= 21q. Redistribution
    # adds <= q, horizontal displacement <= 2q+r/10 < 3q.
    assert 6*F(7, 2)+1+3 == 25
    # Divide the gain in (7) by n. Use n*s/ell >= beta since N>ell.
    gain = BETA*(amin/(1344*root(2).hi)-25*q_over_s)
    assert gain > F(1, 25000)
    print("Uniform inequalities passed for k >= 10^6, D >= 22, .49 <= d < .5.")
    print("All 0 < theta <= 1: strict separation and mean score gain > n/25000.")


def samples():
    """Independently enclose the projected gaps at concrete Pell solutions."""
    for D, x, k in [(22, 5, 1), (25, 5, 0), (33, 9, 4), (37, 7, 2)]:
        assert x*x-3*k*k == D
        while k < 1000:
            x, k = 7*x+12*k, 4*x+7*k
        assert x*x-3*k*k == D and x % 2 == 1
        m = (x-1)//2
        N = m+1
        assert 6 < N < k
        d = (k*root(k*k+1-m*m)-m)/(k*k+1)
        h = root(1-d*d)
        error = m+d-k*h
        assert error.lo <= 0 <= error.hi
        s = BETA/k
        q = s*s/(1+root(1-s*s))
        dp, dx = d+2*q, d-4*q
        hp, he = root(1-dp*dp), root(1-dx*dx)
        assert 0 < dx.lo < dp.hi < F(1, 2)
        assert he.lo > hp.hi
        wmin = (N-6)*(h-hp)+6*(h-he)
        assert (wmin/s).lo > F("1.11") and (wmin-s-q).lo > 0
        # Concrete choice theta = 1. All starts share the same lower bounds.
        r = q/k
        inc = r/(10*m)
        assert (d-m*inc).lo > 0
        step = 1-q+inc
        assert inc.lo > 0 and (step*step+s*s).lo > 1
        assert (2*step).lo > 1 and (2*hp-s).lo > 1
        assert (1+dx-r/5).lo > 1
        for horizontal, vertical in [(d, h), (dp, hp), (dx, he), (dx, hp+s)]:
            gap, rise = horizontal-r/5, vertical+r
            assert gap.lo > 0 and rise.lo > 0
            assert (gap*gap+rise*rise).lo > 1
        print(f"D={D}, k={k}: w/s > 1.11, strict projected gaps passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    fronts()
    samples()
    uniform()
