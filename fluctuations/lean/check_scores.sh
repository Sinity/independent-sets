#!/usr/bin/env bash
# check_scores.sh CHECKOUT : replay against a checkout of Sinity/independent-sets, with the pins of its lake-manifest.json.
# Needs `lake exe cache get` and `lake build Statistics.ClawFree` there first. Writes only to a temp folder.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
work=$(mktemp -d); trap 'rm -rf -- "$work"' EXIT
cd "$repo"
lean --version | grep -F 4.37.1
grep -A8 '"name": "mathlib"\|mathlib4.git' lake-manifest.json | grep -F 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
path=$(lake env printenv LEAN_PATH | tr : '\n' | sed "s#^\([^/]\)#$repo/\1#" | paste -sd:)
export LEAN_PATH="$path:$work"
cp -r "$here/Scores" "$here/CheckScores.lean" "$work/"
cd "$work"
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' Scores/*.lean; then echo "forbidden token"; exit 1; fi
for m in Switch Star Bound Equality Main Unified; do
  echo "Checking Scores.$m"
  lean -j1 -o "Scores/$m.olean" "Scores/$m.lean" >log 2>&1 || { cat log; exit 1; }
  if grep -Ei 'declaration uses|sorryAx' log; then exit 2; fi
done
lean -j1 CheckScores.lean 2>&1 | grep -v 'module system' | tee axioms.log
want=$(grep -c '^#print axioms' CheckScores.lean)
have=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' axioms.log || true)
[ "$want" = "$have" ] || { echo "axiom report mismatch $have/$want"; exit 3; }
echo "All $want declarations use only the standard axioms."
