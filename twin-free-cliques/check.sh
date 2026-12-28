#!/usr/bin/env bash
# Requires the official Lean 4.37.1 distribution on PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1,'
printf 'import Std\nexample (x : Nat) : x + 0 = x := by simp\n' | lean --stdin
report=$(lean -j1 -DwarningAsError=true Trace.lean) || { printf '%s\n' "$report" >&2; exit 1; }
printf '%s\n' "$report"
test "$(grep -c '^#print axioms ' Trace.lean)" -eq 16
test "$(grep -c 'depends on axioms:' <<<"$report")" -eq 16
while read -r _ _ name; do
  grep -Fxq "'CW15.Graph.$name' depends on axioms: [propext, choice, Quot.sound]" <<<"$report" ||
    grep -Fxq "'CW15.Graph.$name' depends on axioms: [propext, Quot.sound]" <<<"$report"
done < <(grep '^#print axioms ' Trace.lean)
report=$(lean -j1 -DwarningAsError=true Clique.lean) || { printf '%s\n' "$report"; exit 1; }
printf '%s\n' "$report"
printf '%s\n' "$report" | python3 -c '
import re, sys
reports = sys.stdin.read().splitlines()
names = set()
for line in reports:
    m = re.fullmatch(r"\x27Clique4\.(\w+)\x27 (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
    if not m or (m[2] and set(m[2].split(", ")) - {"propext", "choice", "Classical.choice", "Quot.sound"}):
        raise SystemExit("Unexpected Lean output " + line)
    names.add(m[1])
expected = {line.split()[2] for line in open("Clique.lean") if line.startswith("#print axioms ")}
if names != expected or not {"upperScale", "lowerScale", "supports"} <= names:
    raise SystemExit("Missing axiom report")
print(len(names), "reports checked")
'
