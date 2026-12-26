"""Rebuild the InfiniteJumps extension in isolation and replay its declarations.

Run after resolving the dependencies, from the repository root:
    lake env python3 -I scripts/check_infinite_lean.py
"""
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "papers" / "square" / "lean"
REPLAY = ROOT / "scripts" / "ReplayInfinite.lean"


def main():
    sources = {p.stem: p for p in sorted(SRC.glob("*.lean"))}
    deps = {}
    for name, path in sources.items():
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", text):
            raise SystemExit(f"Unexpected shortcut in {path}")
        imports = re.findall(r"^import\s+(\S+)", text, re.M)
        deps[name] = [i for i in imports if i in sources]
    order = list(TopologicalSorter(deps).static_order())
    if not order:
        raise SystemExit("No extension sources")
    paths = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep)
             if p and Path(p).resolve() != SRC]
    with tempfile.TemporaryDirectory(prefix="infinite-lean-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]))

        def run(*args):
            subprocess.run(["lean", "-DwarningAsError=true", *args],
                           cwd=tmp, env=env, check=True)

        run("--version")
        for name in order:
            print("Checking", name, flush=True)
            shutil.copyfile(sources[name], Path(tmp) / (name + ".lean"))
            run("-o", name + ".olean", name + ".lean")
        run("--run", str(REPLAY), *order)


if __name__ == "__main__":
    main()
