import Scores.Unified
open HardCore

/-- The claw-free theorem is the special case without claws. -/
example {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : ClawFree G) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (w : V → ℝ) :
    ∑ v, x v * w v ^ 2 / (1 + closedSum G x v) ^ 2 ≤ varianceScore G x w := by
  simpa only [scoreDenominator_of_clawFree hG] using variance_allGraphs_lower_bound G hx w

set_option pp.funBinderTypes true
#print varianceScore
#print expect
#print prob
#print independentSets
#print closedSum
#print localWeight
#print correctedDenominator
#print jointVacancy
#print ComponentHasClaw
#print scoreDenominator
#print starActivity
#check @variance_corrected_lower_bound
#check @variance_corrected_eq_iff
#check @variance_allGraphs_lower_bound
#check @variance_allGraphs_eq_iff
#check @corrected_sharp_at_claw
#print axioms variance_corrected_lower_bound
#print axioms variance_corrected_eq_iff
#print axioms corrected_sharp_at_claw
#print axioms scoreDenominator_of_clawFree
#print axioms variance_allGraphs_lower_bound
#print axioms variance_allGraphs_eq_iff
#print axioms star_center_variance
