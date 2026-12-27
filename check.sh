#!/usr/bin/env bash
# Run with lake env bash check.sh in the repository root.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version
modules=(
  Conjectures/DaviesKangOccupancy/Scalar
  Conjectures/DaviesKangOccupancy/Basic
  Conjectures/DaviesKangOccupancy/Perturb
  Conjectures/DaviesKangOccupancy/Variance
  Conjectures/DaviesKangOccupancy/SqLocal
  Conjectures/DaviesKangOccupancy/SqEntropy
  Conjectures/DaviesKangOccupancy/SqFKG
  Conjectures/DaviesKangOccupancy/SqGraph
  Conjectures/DaviesKangOccupancy/Squares
  IndependentSets/Proof/Definitions
  IndependentSets/Proof/PathBounds
  IndependentSets/Proof/Transport
  IndependentSets/Proof/Cliques
  IndependentSets/Proof/Minimum
  IndependentSets/Proof/Twins
  IndependentSets/Proof/CliqueShift
  IndependentSets/Proof/Benchmark
  IndependentSets/Proof/VarianceLoss
  IndependentSets/Proof/OpenPath
  IndependentSets/Proof/Ordering
  IndependentSets/Proof/Strictness
  IndependentSets/Proof/Assembly
  IndependentSets/Variance
  IndependentSets/MaxDegree
  IndependentSets/Ray
  IndependentSets/Remainder
  IndependentSets/HardCoreVariance
  IndependentSets/Proof/TopSizes
  IndependentSets/Proof/TopEquality
  IndependentSets/HardCoreTop
  IndependentSets
)
for mod in "${modules[@]}"; do
  echo "Checking $mod"
  mkdir -p "$work/$(dirname "$mod")"
  lean -j1 -o "$work/$mod.olean" "$mod.lean" >"$work/detail.log" 2>&1 || { cat "$work/detail.log"; exit 1; }
  if grep -Ei 'sorryAx|declaration uses .sorry.|unsafe declaration|native_decide' "$work/detail.log"; then exit 2; fi
done
lean -j1 Check.lean | tee "$work/axioms.log"
expected=(
  DaviesKangOccupancy.variance_positive
  DaviesKangOccupancy.variance_common
  DaviesKangOccupancy.variance_weighted
  DaviesKangOccupancy.variance_maxDegree
  DaviesKangOccupancy.variance_edgeless
  DaviesKangOccupancy.hasDerivAt_rayGap
  DaviesKangOccupancy.strictMonoOn_rayGap_nonneg
  DaviesKangOccupancy.rayGap_cluster
  DaviesKangOccupancy.VQuant.ordered_wedge
  DaviesKangOccupancy.VQuant.weighted_edge
  DaviesKangOccupancy.VQuant.common_edge
  HardCore.sum_prob
  HardCore.variance_lower_bound
  HardCore.variance_eq_iff
  HardCore.variance_degree_lower_bound
  HardCore.variance_degree_eq_iff
  HardCore.variance_fraction_maxDegree
  HardCore.gap_hasDerivAt
  HardCore.gap_strictMono
  HardCore.mean_lower_bound
  HardCore.mean_eq_iff
  HardCore.log_partition_lower_bound
  HardCore.log_partition_eq_iff
  HardCore.mean_degree_lower_bound
  HardCore.log_partition_degree_lower_bound
  HardCore.variance_score_lower_bound
  HardCore.variance_marginal_lower_bound
  TopSizes.graph_top_cluster
  HardCore.top_sizes_lower_bound
  HardCore.top_sizes_eq_iff
  HardCore.top_sizes_count_lower_bound
  HardCore.top_sizes_count_eq_iff
)
for thm in "${expected[@]}"; do
  grep -F "'$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/axioms.log" >/dev/null || { echo "Unexpected axioms for $thm"; exit 3; }
done
echo "All ${#modules[@]} modules checked. All ${#expected[@]} axiom reports match."
