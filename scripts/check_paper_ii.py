"""Check Paper II's result index against its TeX, Lean audit and replay records.

This is a consistency test. Matching names do not certify that two mathematical
statements have the same meaning. Run the Lean checks separately.
"""
import argparse
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "papers" / "polytopes"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def numbered_results(tex):
    # Paper II numbers all four environments with one counter per section.
    section = number = 0
    for line in tex.splitlines():
        if line.startswith(r"\section{"):
            section += 1
            number = 0
        match = re.match(r"\\begin\{(theorem|lemma|proposition|corollary)\}", line)
        if match:
            number += 1
            yield f"{match[1].capitalize()} {section}.{number}"


def check_index(names):
    text = (PAPER / "AUDIT.md").read_text(encoding="utf-8")
    table = text.split("### Numbered results in Sections 1–5\n", 1)[1].split("\n### ", 1)[0]
    rows = []
    selected = set()
    for line in table.splitlines():
        if not line.startswith("| ") or line.startswith("| Manuscript result "):
            continue
        title, proof, references = (s.strip() for s in line.strip("|").split("|"))
        rows.append(title)
        entries = re.findall(r"`([^`]+)`", references)
        require(entries, f"Missing audit references for {title}")
        for name in entries:
            require(name in names, f"{title} refers to an unaudited declaration {name}")
            selected.add(name)
        for link in re.findall(r"\]\(([^)]+\.lean)\)", proof):
            require((PAPER / link).is_file(), f"Missing source for {title} at {link}")
    expected = list(numbered_results((PAPER / "SeparationPolytopes.tex").read_text(encoding="utf-8")))
    require(rows and rows == expected, f"TeX {expected}\nIndex {rows}")
    return len(rows), len(selected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", type=Path, help="combined output of recheck.sh --kernel")
    args = parser.parse_args()
    commands = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", commands, re.M)
    require(len(names) == len(set(names)), "Duplicate audit declaration")
    rows, count = check_index(names)
    log = (ROOT / "verification" / "lean.txt").read_text(encoding="utf-8")
    kernel = (ROOT / "verification" / "kernel.txt").read_text(encoding="utf-8")
    if args.live:
        output = args.live.read_text(encoding="utf-8")
        end = f"Passed {len(names)} declaration audits."
        before, found, after = output.partition(end)
        require(found and end not in after, "Missing or duplicate live audit summary")
        log = before + found
        # The kernel may collect the same axioms in a different order.
        def counts(text):
            return re.findall(r"^Logical constants: (\d+) including (\d+) theorem declarations$", text, re.M)
        require(counts(after) == counts(kernel) and len(counts(kernel)) == 1,
                "Live logical constant or theorem count differs from the record")
        kernel = after
    modules = re.findall(r"^Checking Separation\.(\w+)$", log, re.M)
    expected = sorted(p.stem for p in (ROOT / "Separation").glob("*.lean"))
    require(sorted(modules) == expected, "Module list differs from the replay record")
    recorded = re.findall(r"^'Separation\.([^']+)' depends on axioms:", log, re.M)
    require(recorded == names, "Declarations differ from the replay record")
    require(log.rstrip().endswith(f"Passed {len(names)} declaration audits."), "Incomplete replay")
    require(f"Project modules: {len(modules)} plus the root module\n" in kernel, "Kernel count mismatch")
    require("Kernel replay passed." in kernel, "Kernel replay incomplete")
    unions = re.findall(r"^Axiom union across all logical declarations: #\[([^\]]*)\]$", kernel, re.M)
    require(len(unions) == 1 and set(map(str.strip, unions[0].split(","))) ==
            {"propext", "Classical.choice", "Quot.sound"}, "Missing or unexpected kernel axiom union")
    print(f"{rows} numbered results. {count} distinct references to {len(names)} audited declarations.")
    print(f"The replay records cover all {len(modules)} modules and the root.")


if __name__ == "__main__":
    main()
