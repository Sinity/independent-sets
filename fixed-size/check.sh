#!/usr/bin/env bash
# Run with lake env bash fixed-size/check.sh in the repository root.
# Compiles the Lean files of this directory, and everything in this repository that they import,
# in a fresh temporary directory. Then checks the axioms of the final statements.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version

imports() { sed -nE 's/^(public )?import ((IndependentSets|Conjectures|FixedSize)[A-Za-z0-9_.]*).*/\2/p' "$1"; }

build() {
  local path=${1//./\/} file dep
  [[ ! -e $work/$path.olean ]] || return 0
  file=$path.lean
  [[ $1 != FixedSize.* ]] || file=fixed-size/$path.lean
  for dep in $(imports "$file"); do build "$dep"; done
  echo "Checking $1"
  mkdir -p "$work/$(dirname "$path")"
  lean -j1 -o "$work/$path.olean" "$file" >"$work/detail.log" 2>&1 || { cat "$work/detail.log"; exit 1; }
  if grep -Ei 'sorryAx|declaration uses .sorry.|unsafe declaration|native_decide' "$work/detail.log"; then exit 2; fi
}

for mod in $(imports fixed-size/Check.lean); do build "$mod"; done
lean -j1 fixed-size/Check.lean | tee "$work/axioms.log"
want=$(grep -c '^#print axioms' fixed-size/Check.lean)
have=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" "$work/axioms.log" || true)
[[ $want == "$have" ]] || { echo "unexpected axiom report"; exit 3; }
echo "All $want statements use only the standard axioms."
