"""Adversarial tests for the compiled proof reader. No search code is used."""
import lzma
from pathlib import Path
import subprocess
import sys


def run(checker, name, data, reason=None):
    result = subprocess.run([checker, name], input=data, capture_output=True)
    if reason is None:
        if result.returncode or f"PASS {name} ".encode() not in result.stdout:
            raise RuntimeError(f"Valid reordered trees rejected: {result.stderr!r}")
    elif (result.returncode != 1 or b"Rejected at byte" not in result.stderr or
          reason.encode() not in result.stderr):
        raise RuntimeError(f"Expected clean rejection for {reason}: {result.returncode} {result.stderr!r}")


def first_tree(data, start):
    """Return end of a root and the node offsets, using only prefix arities."""
    nodes, todo = [], 1
    pos = start + 3
    while todo:
        nodes.append(pos)
        tag = data[pos]
        todo += -1 if tag in b"SLNX" else 1
        pos += 5 if tag == ord("A") else 1
    return pos, nodes


def main(checker):
    here = Path(__file__).resolve().parent / "trees"
    a, b, c = [lzma.decompress((here/(s+".bin.xz")).read_bytes())
               for s in ("six", "seven", "nine")]
    count = 0

    def reject(name, data, reason):
        nonlocal count
        run(checker, name, data, reason)
        count += 1

    # Permuting two complete root proofs must succeed. Substitution of
    # another copy of the same root must fail even if the count is right.
    end, _ = first_tree(a, 0)
    stop, _ = first_tree(a, end)
    run(checker, "six", a[end:stop]+a[:end]+a[stop:])
    reject("six", a[:end]*2+a[stop:], "duplicate root")
    reject("six", b"\x00"*3+a[3:], "invalid root mask")
    reject("six", a[:-1], "unexpected end")
    reject("six", a+b"\x00", "trailing data")

    # Locate real proof nodes, never offsets inside a mask or a cut.
    pos = 0
    found = {}
    for _ in range(84):
        pos, nodes = first_tree(a, pos)
        for i in nodes:
            found.setdefault(a[i], i)
    k = found[ord("T")]
    reject("six", a[:k]+b"A"+bytes(4)+a[k+1:], "non-interior parameter cut")
    reject("six", a[:k]+b"\xff"+a[k+1:], "unknown command")
    reject("six", a[:k]+b"S"+a[k+1:], "unjustified leaf")
    reject("six", a[:k]+b"N"+a[k+1:], "unproved neighborhood")
    for before, after, why in [(b"S",b"L","spacing contradiction"),
                               (b"L",b"N","objective contradiction"),
                               (b"N",b"X","unproved neighborhood")]:
        i = found[before[0]]
        reject("six", a[:i]+after+a[i+1:], why)
    reject("seven", b"\xff\xff\xff"+b[3:], "invalid root mask")
    reject("nine", b"D"+c[1:], "derivative")
    reject("nine", b"S"+c[1:], "gradient subdivision")
    reject("nine", c[:5], "unexpected end")
    print(f"PASS reordered roots accepted and {count} damaged proofs rejected")


if __name__ == "__main__":
    main(sys.argv[1])
