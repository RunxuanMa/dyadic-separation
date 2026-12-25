"""Compare the twelve-site coefficient tables, Lean statements and fresh enclosures.

This is a transcription check. Lean verifies deductions from the stated inputs,
and the square addendum proves the geometric hypotheses.
"""
from fractions import Fraction as Q
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
SQUARE = ROOT / "papers" / "square"


def require(test, what):
    if not test:
        raise SystemExit(f"Twelve-site mismatch in {what}")


def source(name):
    return (ROOT / "Separation" / f"Twelve{name}.lean").read_text(encoding="utf8")


def vector(text, name):
    match = re.search(rf"def {name} : Fin 11 → \w+ :=\s*!\[([^\]]+)\]", text)
    require(match, name)
    entries = [x.strip() for x in match[1].split(",")]
    require(len(entries) == 11, name)
    return entries


def table(suffix):
    text = (SQUARE / f"TwelveSites{suffix}.tex").read_text(encoding="utf8")
    rows = [line[:-2].split("&") for line in text.splitlines()
            if re.fullmatch(r"\d+&[01]&[^&]+&\([.\d]+,[.\d]+\)&[^&]+\\\\", line)]
    require([int(row[0]) for row in rows] == list(range(1, 12)), f"rows {suffix}")
    return rows


def interval(text):
    a, b = text.strip("()").split(",")
    return Q(a), Q(b)


def main():
    actual = subprocess.check_output(
        [sys.executable, "-B", "jets.py"], cwd=SQUARE / "twelve", text=True)
    recorded = (ROOT / "verification" / "twelve.txt").read_text(encoding="utf8")
    require(actual == recorded.split("=== jets.py ===\n")[1].split("=== verify_tail.py ===")[0],
            "fresh jet transcript")

    def enclosure(key):
        matches = re.findall(rf"^{re.escape(key)} (?:-?[\d.]+ < )?"
                             r"\[(-?\d+),(-?\d+)\]/10\^(\d+)", actual, re.M)
        require(len(matches) == 1, key)
        a, b, e = map(int, matches[0])
        return Q(a, 10**e), Q(b, 10**e)

    def within(key, bounds):
        a, b = enclosure(key)
        require(bounds[0] < a <= b < bounds[1], key)

    rows = table("")
    require(rows == table("-zh"), "English and Chinese tables")
    atlas = source("Atlas")
    kinds = vector(atlas, "event")
    floors = [list(map(int, vector(source("Kinks"), side+"Floor"))) for side in ("left", "right")]
    classification = source("Classification")
    roots = {int(i): (Q(lo), Q(hi)) for lo, i, hi in re.findall(
        r"\(([\d.]+) < d\.a (\d+) ∧ d\.a \2 < ([\d.]+)\)", classification)}
    require(set(roots) == {i for i, k in enumerate(kinds) if k == "root"}, "root indices")
    for i, (j, depth, left, right, arrow) in enumerate(rows):
        require(int(depth) == int(kinds[i] == "root"), f"depth s{j}")
        if i in roots:
            require(left == arrow == r"\text{--}" and interval(right) == roots[i], f"root s{j}")
            continue
        for side, cell, floor in zip(("left", "right"), (left, right), floors):
            n = floor[i]
            band = Q(n, 10**7), Q(n+1, 10**7)
            require(interval(cell) == band, f"{side} s{j}")
            within(f"s{j} {side} loss", band)
        up = kinds[i] == "tie"
        require((floors[0][i] > floors[1][i]) == up and
                arrow == (r"\uparrow" if up else r"\downarrow"), f"slope s{j}")
        if up:
            item = re.search(rf"^  gap{j} : (.+)$", atlas, re.M)[1]
            a, b = enclosure(f"s{j} moment difference")
            lo, hi = item.split(" < ")
            require((lo == f"d.gap {i}" and b < Q(hi)) or
                    (hi == f"d.gap {i}" and Q(lo) < a), f"moment s{j}")
    for i, key in [(1, "s2 coefficient"), (4, "s5 firstC"), (6, "s7 coefficient")]:
        within(key, roots[i])
    # Unscaled directional weights and contact derivatives. Read the two
    # rationals directly from the Lean hypotheses, including negative signs.
    for name in ("tC", "xC", "tE", "xE", "weightC", "weightE"):
        clause = source("Release").split(f"  {name} : ", 1)[1].split("\n  ", 1)
        fields = clause[0] + (clause[1].split("\n", 1)[0] if clause[0].endswith("∧") else "")
        within("s5 "+name, tuple(map(Q, re.findall(r"-?\d+\.\d+", fields))))
    for key, src in [("s7 tail", source("Seventh").split("def Seventh ", 1)[1]),
                     ("s7 weight", classification.split("theorem root_bounds ", 1)[1])]:
        within(key, tuple(map(Q, re.findall(r"\d+\.\d+", src)[:2])))
    print("Both tables agree with Lean and the fresh jet checks. "
          "11 orders, 4 root bands, 14 slope bands and 5 orbit gaps passed.")


if __name__ == "__main__":
    main()
