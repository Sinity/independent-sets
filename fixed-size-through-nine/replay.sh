#!/usr/bin/env bash
# Repeats the exact checks of the paper, about a minute. With --lean also the Lean proofs, which need the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"; out=$(mktemp -d); ids=()
for f in local insert pairs spot; do python3 -B -I "programs/$f.py" > "$out/$f" & ids+=($!); done
for i in "${ids[@]}"; do wait "$i"; done
cat "$out"/local "$out"/insert "$out"/pairs "$out"/spot
grep -qx 'order 51780' "$out/local"; grep -q '^lists 295926 ' "$out/insert"; grep -qx 'total 139118 2790493' "$out/pairs"
if [ "${1-}" = --lean ]; then cd ..; lake env bash fixed-size/check.sh; lake env bash fixed-size-nine/lean/check.sh; fi
echo 'ALL OK'
