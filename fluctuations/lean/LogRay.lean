import IndependentSets.HardCoreVariance
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped Classical
open DaviesKangOccupancy Real
noncomputable section
namespace HardCore
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) {x : V → ℝ}

def logRay (x : V → ℝ) : ℝ → ℝ := logGap G x ∘ Real.exp

/-- Restrict once, before differentiating. The support does not move with t. -/
theorem logGap_support_deriv (hx : ∀ v, 0 ≤ x v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logGap G x) (meanGap G x t / t) t := by
  have hoff (s : ℝ) : ∀ v, v ∉ Set.range (inc x) → s * x v = 0 := by
    intro v hv
    rw [off_support hx v hv, mul_zero]
  have restrictGap : logGap G x = logGap (G.comap (inc x)) (x ∘ inc x) := by
    funext s
    have hz : Z G (fun v => s * x v) =
        Z (G.comap (inc x)) (fun w => s * (x ∘ inc x) w) :=
      S_card_transport G (inc x) (fun v => s * x v) (hoff s) (fun _ => (1 : ℝ))
    have hs := sum_support G hx (fun r => r⁻¹ * Real.log (1 + s * r))
    simp only [← mul_assoc, ← div_eq_mul_inv] at hs
    rw [logGap, logGap, hz, hs]
  have restrictMean : meanGap G x t = rayGap (G.comap (inc x)) (x ∘ inc x) t := by
    rw [meanGap_eq, rayGap, rayGap,
      occ_transport G (inc x) (fun v => t * x v) (hoff t),
      bnd_transport G (inc x) (fun v => t * x v) (hoff t)]
    <;> rfl
  rw [restrictGap, restrictMean]
  exact hasDerivAt_logGap (G.comap (inc x)) (x := x ∘ inc x) inc_pos ht

theorem logRay_first (hx : ∀ v, 0 ≤ x v) (a : ℝ) :
    HasDerivAt (logRay G x) (meanGap G x (Real.exp a)) a := by
  have h := (logGap_support_deriv G hx (Real.exp_pos a)).comp a (hasDerivAt_exp a)
  rw [div_mul_cancel₀ _ (Real.exp_pos a).ne'] at h
  exact h

theorem logRay_second (hx : ∀ v, 0 ≤ x v) (a : ℝ) :
    HasDerivAt (deriv (logRay G x))
      (varianceSize G (fun v => Real.exp a * x v) -
        ∑ v, Real.exp a * x v / (1 + closedSum G (fun w => Real.exp a * x w) v) ^ 2) a := by
  have he : deriv (logRay G x) = meanGap G x ∘ Real.exp :=
    funext fun b => (logRay_first G hx b).deriv
  rw [he]
  have h := (gap_hasDerivAt G hx (Real.exp_pos a)).comp a (hasDerivAt_exp a)
  rw [div_mul_cancel₀ _ (Real.exp_pos a).ne'] at h
  exact h

theorem logRay_curvature (hx : ∀ v, 0 ≤ x v) (a : ℝ) :
    0 ≤ deriv (deriv (logRay G x)) a ∧
    (deriv (deriv (logRay G x)) a = 0 ↔ IsCliqueUnion (G.induce {v | 0 < x v})) := by
  have hy : ∀ v, 0 ≤ Real.exp a * x v := fun v => mul_nonneg (Real.exp_pos a).le (hx v)
  have hs : {v | 0 < Real.exp a * x v} = {v | 0 < x v} := by
    ext v
    exact mul_pos_iff_of_pos_left (Real.exp_pos a)
  rw [(logRay_second G hx a).deriv, sub_nonneg, sub_eq_zero, variance_eq_iff G hy, hs]
  exact ⟨variance_lower_bound G hy, Iff.rfl⟩

/-- At every finite log scale the *value* has exactly the curvature zero set. -/
theorem logRay_zero_iff (hx : ∀ v, 0 ≤ x v) (a : ℝ) :
    logRay G x a = 0 ↔ IsCliqueUnion (G.induce {v | 0 < x v}) := by
  have hy : ∀ v, 0 ≤ Real.exp a * x v := fun v => mul_nonneg (Real.exp_pos a).le (hx v)
  have hs : {v | 0 < Real.exp a * x v} = {v | 0 < x v} := by
    ext v
    exact mul_pos_iff_of_pos_left (Real.exp_pos a)
  have h := log_partition_eq_iff G hy
  rw [hs] at h
  simp only [partition_eq, closedSum_eq, sN_scale, mul_div_mul_left _ _ (Real.exp_pos a).ne'] at h
  simpa only [logRay, Function.comp_apply, logGap, sub_eq_zero] using h

theorem logRay_strict_iff (hx : ∀ v, 0 ≤ x v) :
    StrictConvexOn ℝ Set.univ (logRay G x) ↔
      ¬ IsCliqueUnion (G.induce {v | 0 < x v}) := by
  constructor
  · intro h hc
    have hz : ∀ a, logRay G x a = 0 := fun a => (logRay_zero_iff G hx a).2 hc
    have bad := h.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
      (by norm_num)
    simp [hz] at bad
  · intro hc
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_univ)
      (fun a _ => (logRay_first G hx a).continuousAt.continuousWithinAt) ?_
    rw [interior_univ]
    refine strictMonoOn_of_deriv_pos (convex_univ)
      (fun a _ => (logRay_second G hx a).continuousAt.continuousWithinAt) ?_
    intro a _
    obtain ⟨hn, he⟩ := logRay_curvature G hx a
    exact lt_of_le_of_ne hn (fun h => hc (he.mp h.symm))

theorem logRay_convex (hx : ∀ v, 0 ≤ x v) :
    ConvexOn ℝ Set.univ (logRay G x) := by
  by_cases hc : IsCliqueUnion (G.induce {v | 0 < x v})
  · have hz : ∀ a, logRay G x a = 0 := fun a => (logRay_zero_iff G hx a).2 hc
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ u v _ _ _
    simp [hz]
  · exact ((logRay_strict_iff G hx).2 hc).convexOn

end HardCore
#print axioms HardCore.logGap_support_deriv
#print axioms HardCore.logRay_first
#print axioms HardCore.logRay_second
#print axioms HardCore.logRay_curvature
#print axioms HardCore.logRay_zero_iff
#print axioms HardCore.logRay_strict_iff
#print axioms HardCore.logRay_convex
