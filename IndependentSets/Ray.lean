import IndependentSets.Variance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace DaviesKangOccupancy

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℝ)

/-- The additive occupancy gap along a ray of activities. -/
noncomputable def rayGap (t : ℝ) : ℝ :=
  occ G (fun v => t * x v) - bnd G (fun v => t * x v)

/-- Recenter the unit-scale identities at the activities t x. -/
theorem hasDerivAt_rayGap (hx : ∀ v, 0 ≤ x v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (rayGap G x) (vg G (fun v => t * x v) / t) t := by
  have hy : ∀ v, 0 ≤ t * x v := fun v => mul_nonneg ht.le (hx v)
  have h : HasDerivAt (rayGap G (fun v => t * x v)) (vg G (fun v => t * x v)) 1 :=
    (hasDerivAt_occ_scale (G := G) hy).sub (hasDerivAt_bnd_scale (G := G) hy)
  have hd : HasDerivAt (fun s : ℝ => s / t) (1 / t) t :=
    (hasDerivAt_id t).div_const t
  have e : rayGap G (fun v => t * x v) ∘ (fun s : ℝ => s / t) = rayGap G x := by
    funext s
    simp only [Function.comp_apply, rayGap, ← mul_assoc, div_mul_cancel₀ _ ht.ne']
  have hc := h.comp_of_eq t hd (div_self ht.ne').symm
  rwa [e, ← mul_div_assoc, mul_one] at hc

theorem deriv_rayGap (hx : ∀ v, 0 ≤ x v) {t : ℝ} (ht : 0 < t) :
    deriv (rayGap G x) t = vg G (fun v => t * x v) / t :=
  (hasDerivAt_rayGap G x hx ht).deriv

/-- Continuity at the origin uses the original denominators, without division by t. -/
theorem continuousOn_rayGap (hx : ∀ v, 0 ≤ x v) :
    ContinuousOn (rayGap G x) (Set.Ici 0) := by
  have hy (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : ∀ v, 0 ≤ t * x v :=
    fun v => mul_nonneg ht (hx v)
  have hY : Continuous (fun t : ℝ => Y G (fun v => t * x v)) := by
    unfold Y S wt
    fun_prop
  have hZ : Continuous (fun t : ℝ => Z G (fun v => t * x v)) := by
    unfold Z S wt
    fun_prop
  refine ContinuousOn.sub (hY.continuousOn.div hZ.continuousOn
    (fun t ht => (Z_pos (G := G) (hy t ht)).ne')) ?_
  change ContinuousOn (fun t : ℝ => bnd G (fun v => t * x v)) (Set.Ici 0)
  unfold bnd
  apply continuousOn_finsetSum
  intro v _
  have hn : Continuous (fun t : ℝ => t * x v) := by fun_prop
  have hd : Continuous (fun t : ℝ => 1 + sN G (fun w => t * x w) v) := by
    unfold sN
    fun_prop
  exact hn.continuousOn.div hd.continuousOn (fun t ht =>
    (add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) (hy t ht) v)).ne')

theorem strictMonoOn_rayGap_nonneg (hx : ∀ v, 0 < x v) (hG : ¬ Cluster G) :
    StrictMonoOn (rayGap G x) (Set.Ici 0) := by
  have hx' := fun v => (hx v).le
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuousOn_rayGap G x hx')
  rw [interior_Ici]
  intro t ht
  have ht' : 0 < t := ht
  rw [deriv_rayGap G x hx' ht']
  obtain ⟨hn, he⟩ := variance_positive G (fun v => t * x v) (fun v => mul_pos ht' (hx v))
  exact div_pos (lt_of_le_of_ne hn (fun h => hG (he.mp h.symm))) ht'

theorem strictMonoOn_rayGap (hx : ∀ v, 0 < x v) (hG : ¬ Cluster G) :
    StrictMonoOn (rayGap G x) (Set.Ioi 0) :=
  (strictMonoOn_rayGap_nonneg G x hx hG).mono Set.Ioi_subset_Ici_self

theorem rayGap_cluster (hx : ∀ v, 0 ≤ x v) (hG : Cluster G) {t : ℝ} (ht : 0 ≤ t) :
    rayGap G x t = 0 :=
  sub_eq_zero.mpr (cluster_occ_eq hG (fun v => mul_nonneg ht (hx v)))

theorem rayGap_zero : rayGap G x 0 = 0 := by
  simp [rayGap, occ_eq_sum, bnd]

/-- The path 0–1–2 with unit activities witnesses strictness, including the endpoint. -/
example :
    let P := SimpleGraph.fromRel (fun i j : Fin 3 => i.val + 1 = j.val)
    0 < rayGap P (fun _ => 1) 1 := by
  intro P
  have hn : ¬ Cluster P := by
    intro h
    have e := h 0 1 2 (by decide) (by decide) (by decide)
    exact (by decide : ¬ P.Adj 0 2) e
  have h := strictMonoOn_rayGap_nonneg P (fun _ => 1) (fun _ => one_pos) hn
  simpa only [rayGap_zero] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one


end DaviesKangOccupancy
