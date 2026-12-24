"""Compile and replay the finite checks in the square supplement."""

import argparse
import difflib
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parent
SOURCES = {
    5: ("verify.py", "five_strict.py"),
    6: ("six.cpp",),
    7: ("seven.cpp",),
    8: ("eight_bounds.py",),
    9: ("nine.cpp",),
}


def replay(source, temporary, sanitise):
    start = time.monotonic()
    print("Running", source, flush=True)
    path = ROOT / source
    if path.suffix == ".cpp":
        out = temporary / path.stem
        compiler = shlex.split(os.environ.get("CXX", "g++"))
        options = ["-O3", "-std=c++17", "-DINTEGER_ROOT", "-DNO_SYMMETRY"]
        if sanitise:
            options += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
        subprocess.run(compiler + options + [str(path), "-o", str(out)], check=True)
        command = [str(out)]
    else:
        command = [sys.executable, "-E", "-B", str(path)]
    actual = subprocess.run(command, stdout=subprocess.PIPE, text=True,
                            check=True, cwd=temporary).stdout
    record = ROOT / "expected" / (path.stem + ".txt")
    expected = record.read_text(encoding="utf-8")
    if actual != expected:
        diff = difflib.unified_diff(expected.splitlines(True), actual.splitlines(True),
                                    fromfile=record.name, tofile="replay")
        raise RuntimeError("Transcript differs\n" + "".join(diff))
    print(f"  PASS  {source}  ({time.monotonic() - start:.1f} s)", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", metavar="N",
                        help="select any of 5, 6, 7, 8, 9 (default all)")
    parser.add_argument("--sanitize", action="store_true",
                        help="enable undefined-behaviour checks in C++")
    args = parser.parse_args()
    sizes = args.sizes or list(SOURCES)
    if any(n not in SOURCES for n in sizes):
        parser.error("each N must be 5, 6, 7, 8 or 9")
    with tempfile.TemporaryDirectory(prefix="square-replay-") as directory:
        for n in sizes:
            for source in SOURCES[n]:
                replay(source, Path(directory), args.sanitize)
    print("All selected finite checks passed and matched the transcripts.")


if __name__ == "__main__":
    main()
