"""Export the original unsymmetrized C++ searches as preorder certificates.

Only the producer needs the original sources. The checker consumes raw bytes.
"""
import argparse
import lzma
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCES = HERE.parent / "supplement"

RECORDER = r"""
#include <cstdio>
#include <cstdlib>
namespace record {
void byte(unsigned x) {
    if (std::putchar(static_cast<int>(x & 255)) == EOF) std::abort();
}
void word(unsigned x, int bytes) {
    for (int j=0; j<bytes; ++j) byte(x >> (8*j));
}
template<class Boxes> void grid(const Boxes& b) {
    const unsigned nx = b.size()==9 ? 5 : 3;
    const unsigned ny = b.size()==9 ? 4 : 3;
    unsigned mask = 0;
    for (const auto& p : b) {
        unsigned x=p[0].lo/(300000000/nx), y=p[1].lo/(300000000/ny);
        mask |= 1u << (x+nx*y);
    }
    word(mask,3);
}
void cut(unsigned lo, unsigned hi, unsigned m) {
    if (m==(lo+hi)/2) byte('T');
    else { byte('A'); word(m,4); }
}
}
"""


def instrument(name):
    s = (SOURCES / (name + ".cpp")).read_text()
    # Insert writes at the existing counter updates. Refuse a source layout
    # change rather than silently emitting an incomplete traversal.
    visits = {"six": 4, "seven": 4, "nine": 1}[name]
    def patch(pattern, replacement, count=visits):
        nonlocal s
        s, n = re.subn(pattern, replacement, s)
        if n != count:
            raise ValueError(f"{name}: expected {count} sites for {pattern}, found {n}")

    patch(r"\+\+roots;visit\((boxes|b),", r"record::grid(\1);++roots;visit(\1,")
    for counter, op in [("impossible","S"), ("low","L"), ("nearby","N"),
                        ("bad","X"), ("exc","X"), ("corners","X")]:
        expected = {"bad": int(name=="six"), "exc": int(name=="six"),
                    "corners": int(name=="seven")}.get(counter, visits)
        patch(r"\+\+" + counter + ";return;", f"record::byte('{op}');++{counter};return;", expected)
    patch(r"\+\+splitP;", "record::byte(2*index+axis);++splitP;")
    patch(r"visit\(b,Range\(rg\.l,m\),depth\+1\);",
          r"record::cut(rg.l,rg.h,m);\g<0>", visits-int(name=="six"))
    if name == "six":
        patch(r"visit\(b,l,m,lower\(m\),depth\+1\);", r"record::cut(l,h,m);\g<0>", 1)
    if name == "nine":
        patch(r"\+\+gleaves;return;", "record::byte('D');++gleaves;return;")
        patch(r"proveG\(Range\(rg\.l,m\)\);", r"record::byte('B');\g<0>")
    # Preserve the normal transcript separately from the proof stream.
    return RECORDER + s.replace("std::cout", "std::cerr")


def export(name, dest, packed):
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / name
        src = exe.with_suffix(".cpp")
        src.write_text(instrument(name))
        subprocess.run(shlex.split(os.environ.get("CXX", "g++")) +
                       ["-std=c++17", "-O3", "-DNO_SYMMETRY", "-DINTEGER_ROOT",
                        str(src), "-o", str(exe)], check=True)
        proc = subprocess.run([str(exe)], capture_output=True, check=True)
        if proc.stderr.splitlines() != (SOURCES / "expected" / (name+".txt")).read_bytes().splitlines():
            raise ValueError(f"{name}: unexpected producer transcript: {proc.stderr[:200]!r}")
        data = proc.stdout
        path = dest/(name + (".bin.xz" if packed else ".bin"))
        path.write_bytes(lzma.compress(data) if packed else data)
        print(name, len(data), "proof bytes written to", path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name", choices=["six", "seven", "nine"])
    parser.add_argument("directory", type=Path)
    parser.add_argument("--xz", action="store_true")
    args = parser.parse_args()
    export(args.name, args.directory, args.xz)
