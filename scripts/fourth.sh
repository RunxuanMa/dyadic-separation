#!/usr/bin/env bash
# Check the unit-square fourth-root extension without modifying the checkout.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
src="$root/papers/fourth-root"
case "${1:-}" in
  ""|--kernel) ;;
  *) echo "usage: bash scripts/fourth.sh [--kernel]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
# Copy only the files covered by the manifest. Avoid stale Lake artefacts.
python3 -I - "$src" "$tmp" <<'PY'
from pathlib import Path
from hashlib import sha256
import sys
src, dst = map(Path, sys.argv[1:])
lines = (src / 'SHA256SUMS').read_text(encoding='utf-8').splitlines()
for line in lines:
    digest, name = line.split('  ', 1)
    p = Path(name)
    if p.is_absolute() or '..' in p.parts:
        raise SystemExit(f'Invalid manifest path {p}')
    data = (src / p).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f'Checksum failed for {p}')
    (dst / p).parent.mkdir(parents=True, exist_ok=True)
    (dst / p).write_bytes(data)
print(f'Checked {len(lines)} files.')
PY
cd "$tmp"
python3 -I prepare.py --base "$root"
(
  cd certificates
  python3 -B geometric10.py
  python3 -I local16.py
  python3 -I Square19.py
)
if [[ ${1:-} == --kernel ]]; then
  bash run.sh --base "$root"
else
  (cd certificates && python3 -I NextAngles.py)
fi
