#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
if [[ $# -eq 0 ]]; then
  pass=$(ls -1t "$root"/.checks/rebuild-*/PASS | head -1)
  dest=$(dirname "$pass")
else
  dest=$(realpath "$1")
fi
test -f "$dest/PASS" || { echo "Run verify.sh first."; exit 1; }
test -f "$dest/lib/Quantitative.olean"
test -f "$dest/lib/Unconditional.olean"
out=$(mktemp -d "$dest/gaps-XXXXXXXX")
mkdir -p "$out/lib"
export LEAN_PATH="$out/lib:$dest/lib:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
echo "Lean base $dest"
echo "Gaps build $out"
lean --version | tee "$out/version.txt"
grep -Fq 'version 4.24.0' "$out/version.txt"
cd "$root/Gaps"
for m in Layers Exponents Modulus Bands GapMain Growth Values Counting Witnesses SunGaps Consequences GapAudit; do
  echo "Checking $m"
  lean -j1 -t0 -s 262144 -DwarningAsError=true -o "$out/lib/$m.olean" "$m.lean" 2>&1 | tee "$out/$m.log"
done
cd "$root"
python3 audit-gaps.py "$out"
echo "PASS | gaps clean build" | tee "$out/PASS"
