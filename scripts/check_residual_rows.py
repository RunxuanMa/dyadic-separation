"""Exact test of (1) in ResidualRows.md for the 34 earlier exceptions."""
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).with_name("check_diagonal_wave.py")))
cases = previous["EXPECTED"]

survivors = []
for g, rows in cases.items():
    for D, x, y in rows:
        d = 3*y*y-x*x
        assert g*g*d == D
        r = pow(x, -1, y) if y > 1 else 0
        l = (1-r*x)//y
        assert l*y+r*x == 1
        a = x*l+3*y*r
        # sqrt(3) is between 1 and 2, so d*g*z = h + sqrt(3).
        h = -a - d*((1-a)//d)
        # D*(1-z) > 4*sqrt(3)*g iff g*d-h > 5*sqrt(3).
        if not (g*d-h > 0 and (g*d-h)**2 > 75):
            survivors.append((g, D, x, y))
assert survivors == [
    (1, 2, -1, 1), (1, 3, 0, 1), (1, 11, -1, 2), (1, 11, 1, 2),
    (1, 23, -2, 3), (2, 8, -1, 1), (2, 12, 0, 1),
]
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    print(f"Checked {sum(map(len, cases.values()))} initial pairs, 7 remaining.")
    print(survivors)
