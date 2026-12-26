"""Exact finite tests for RowPopulation.md, FrontLock.md and MixedRows.md."""
from math import isqrt
from pathlib import Path
from runpy import run_path

WAVES = run_path(str(Path(__file__).with_name("check_diagonal_wave.py")))["EXPECTED"]


def population():
    targets = (1, 6, 9, 13)
    starts = {(x, y) for d in targets for y in range(isqrt(d)+1)
              for x in [isqrt(3*y*y+d)] if x*x-3*y*y == d and x > 2*y}
    assert starts == {(1, 0), (3, 1), (3, 0), (4, 1), (5, 2)}
    assert sum((x % 2)+(y % 2) for x, y in starts) == 6
    assert sum(map(len, WAVES.values())) == 34
    cases = [(1, x, y, x*x-3*y*y) for x, y in starts]
    cases += [(g, x, y, -D) for g, rows in WAVES.items() for D, x, y in rows]
    seen = {}
    for g, x, y, D in cases:
        for _ in range(40):
            x, y = 2*x+3*y, x+2*y
            M, k = g*x, g*y
            assert M*M-3*k*k == D
            if (D > 0 and M % 2 == 0) or k < 1000:
                continue
            n = ((M+1)*(k+1)+1)//2
            assert n not in seen
            seen[n] = (M, k)
            # Check |M-sqrt(3) k| < 1/2 and that the k windows
            # of the continuous model (sqrt(3) k+1)(k+1) bracket 2n.
            assert (2*M-1)**2 < 12*k*k < (2*M+1)**2
            for j in (2*k-1, 2*k+1):
                assert 8*n > 2*(j+2)
                assert ((8*n-2*(j+2))**2 > 3*(j*(j+2))**2) == (j < 2*k)
    print(len(seen), "distinct large arithmetic candidates in the finite test.")


def endpoints():
    # First row anchored at left. The lower obstruction permits only
    # p=m. The reversed, complemented upper obstruction would require
    # the final column added to be the unanchored column at height k.
    for N in range(2, 501):
        p = N-1
        high = {p}
        for j in range(1, N):
            direction = 1 if j % 2 else -1
            added = {(i+direction) % N for i in high}-high
            assert len(added) == 1
            high.update(added)
        last, = added
        assert last != (0 if N % 2 else N-1)
    print("Front endpoint tests passed through 500 columns.")


def wall_counts():
    for length in range(1, 1001):
        assert 2*((length+2)//2)-length == 2-length % 2
        assert (length+2)//2+(max(length-3, 0)+1)//2 <= length
    print("Mixed row wall counts passed through 1000 gaps.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    population()
    endpoints()
    wall_counts()
