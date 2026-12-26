"""Build every paper module from source; replay all of them in one environment.

Run from the repository root with the external dependencies available:
    lake env python3 -I papers/jamming/check/rebuild.py --jobs 2
Only the Lean toolchain and compiled external packages are prerequisites.
No project object files are used. No network operations are performed here.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
SRC = HERE.parent / "lean"
MODULE = re.compile(r"Jammed\.[A-Za-z0-9_]+")
IMPORT = re.compile(r"^import[ \t]+([a-zA-Z0-9_.]+)\s*$", re.MULTILINE)
BAD = re.compile(r"\b(?:sorry|admit|axiom|native_decide|sorryAx|implemented_by)\b")


def inputs():
    src, graph = {}, {}
    digest = hashlib.sha256()
    for path in sorted(SRC.rglob("*.lean")):
        name = ".".join(path.relative_to(SRC).with_suffix("").parts)
        body = path.read_text(encoding="utf-8")
        if not MODULE.fullmatch(name) or BAD.search(body):
            raise SystemExit(f"Unexpected module name or forbidden token in {path}")
        imports = IMPORT.findall(body)
        if not imports or any(not i.startswith(("Mathlib.", "Jammed.")) for i in imports):
            raise SystemExit(f"Unexpected imports in {path}")
        graph[name] = tuple(i for i in imports if i.startswith("Jammed."))
        src[name] = body
        digest.update(f"{name}\0{body}\0".encode())
    missing = set().union(*graph.values()) - src.keys()
    if not src or missing:
        raise SystemExit(f"Incomplete source set; missing {sorted(missing)}")
    return src, graph, digest.hexdigest()


def build(tmp, jobs):
    sources, graph, digest = inputs()
    order = list(TopologicalSorter(graph).static_order())
    paths = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep)
             if p and not (Path(p).resolve() / "Jammed").exists()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(tmp), *paths]))
    env.setdefault("LEAN_NUM_THREADS", "2")

    def run(*args):
        subprocess.run(["lean", "-DwarningAsError=true", *args], cwd=tmp, env=env, check=True)

    run("--version")
    print(f"Source modules: {len(order)}\nNormalized source SHA256: {digest}", flush=True)
    (tmp / "Jammed").mkdir()
    for name, body in sources.items():
        src = tmp / (name.replace(".", "/") + ".lean")
        src.write_text(body, encoding="utf-8", newline="\n")

    def compile_one(name):
        stem = name.replace(".", "/")
        t = time.monotonic()
        run("-o", stem + ".olean", stem + ".lean")
        return time.monotonic() - t

    ready, running = [], {}
    ts = TopologicalSorter(graph)
    ts.prepare()
    count = 0
    with ThreadPoolExecutor(max_workers=jobs) as exe:
        while ts.is_active():
            ready.extend(sorted(ts.get_ready()))
            while ready and len(running) < jobs:
                name = ready.pop(0)
                running[exe.submit(compile_one, name)] = name
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                name = running.pop(future)
                elapsed = future.result()
                ts.done(name)
                count += 1
                print(f"[{count}/{len(order)}] {name} ({elapsed:.1f}s)", flush=True)
    print("Replaying the entire project against the external dependencies", flush=True)
    run("--run", str(HERE / "Replay.lean"), *order)
    if inputs()[2] != digest:
        raise SystemExit("Sources changed during verification")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--jobs", type=int, default=1, help="simultaneous Lean processes")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="jamming-lean-") as tmp:
        build(Path(tmp), args.jobs)


if __name__ == "__main__":
    main()
