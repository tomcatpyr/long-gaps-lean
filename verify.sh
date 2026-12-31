#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
mkdir -p "$root/.checks"
dest=$(mktemp -d "$root/.checks/rebuild-XXXXXXXX")
mkdir -p "$dest/lib"
export LEAN_PATH="$dest/lib:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
echo "Lean build $dest"
lean --version | tee "$dest/version.txt"
grep -Fq 'version 4.24.0' "$dest/version.txt"
check() {
  local m="$1"
  shift
  mkdir -p "$dest/lib/$(dirname "$m")" "$dest/$(dirname "$m")"
  echo "Checking $m"
  lean -j1 -t0 -s 262144 -DwarningAsError=true "$@" -o "$dest/lib/$m.olean" "$m.lean" 2>&1 | tee "$dest/$m.log"
}
cd "$root/Src"
while read -r m; do check "$m" -DautoImplicit=false -DrelaxedAutoImplicit=false </dev/null; done < "$root/pnt-modules.txt"
for m in Basic Sequences Geometry Averages Support Scale PrimeInput Simultaneous Flexible Divisors Dyadic Progressions Weighted Vaughan Window Product Main Differences First Gram Spacing Parameters Induction Residue MonotoneSum DivisorCost Rates Slices TypeOne FirstResults Pairs Row WeightedGram TypeTwo Unconditional RealFrequency ThreeIndices Cover FiniteGaps Weights Quantitative Audit; do check "$m"; done
cd "$root"
python3 audit.py "$dest"
echo "PASS | full clean build" | tee "$dest/PASS"
