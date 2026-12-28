import Scores.Equality

/-!
# Scores of either sign on graphs with claws

`I` is a random independent set of the hard-core model on a finite simple graph `G` with activities
`x ≥ 0`, and `c` is any real score. `H v = 1 + x(N[v])`.

The bound `Var ∑_{v ∈ I} c v ≥ ∑ x v * c v ^ 2 / H v ^ 2` fails on every graph with a claw. Here
`H v ^ 2` is replaced by an explicit denominator computed from the activities within distance two.

* `variance_corrected_lower_bound`: the bound on every graph, with an additional edge term.
* `variance_corrected_eq_iff`: all cases of equality.
* `corrected_sharp_at_claw`: at the center of any claw no smaller order of growth is possible.
-/

open Finset DaviesKangOccupancy
open scoped Classical Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace HardCore
universe u
variable {V : Type u} [Fintype V]

/-! ### Definitions -/

/-- closed neighborhood. -/
def closedNbhd (G : SimpleGraph V) (v : V) : Finset V := insert v (G.neighborFinset v)

/-- total weight of the independent sets inside `A` which satisfy `P`. -/
def localWeight (G : SimpleGraph V) (x : V → ℝ) (A : Finset V) (P : Finset V → Prop) : ℝ :=
  ∑ T ∈ A.powerset.filter (fun T : Finset V => G.IsIndepSet (T : Set V) ∧ P T), ∏ t ∈ T, x t

/-- The corrected denominator: `H v ^ 2`, plus the weight of the independent sets of at least two
neighbors of `v`, plus `x u * H u * (1 - 1 / W)` for each neighbor `u`, where `W` is the weight of
the independent sets of neighbors of `v` which avoid `N[u]`. -/
def correctedDenominator (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ :=
  (1 + closedSum G x v) ^ 2 + localWeight G x (G.neighborFinset v) (fun T : Finset V => 2 ≤ T.card) +
    ∑ u ∈ G.neighborFinset v, x u * (1 + closedSum G x u) *
      (1 - 1 / localWeight G x (G.neighborFinset v \ closedNbhd G u) (fun _ => True))

/-- probability that `I` has no vertex in `N[u]` or `N[v]`. -/
def jointVacancy (G : SimpleGraph V) (x : V → ℝ) (u v : V) : ℝ :=
  expect G x fun I => if Disjoint I (closedNbhd G u ∪ closedNbhd G v) then 1 else 0

/-! ### Translation -/

theorem closedNbhd_eq (G : SimpleGraph V) (v : V) : closedNbhd G v = nb G v := by
  ext u; simp [closedNbhd, mem_nb, SimpleGraph.mem_neighborFinset]

theorem neighbor_eq (G : SimpleGraph V) (v : V) : G.neighborFinset v = nO G v := by
  ext u; simp [mem_nO, SimpleGraph.mem_neighborFinset]

theorem localWeight_eq (G : SimpleGraph V) (x : V → ℝ) (A : Finset V) (P : Finset V → Prop) :
    localWeight G x A P = ∑ T ∈ (fam G A).filter P, wt x T := by
  rw [localWeight, fam, filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext T; simp [indep_iff_isIndepSet]

theorem correctedDenominator_eq (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    correctedDenominator G x v = Ld G x v := by
  have h1 : localWeight G x (nO G v) (fun T : Finset V => 2 ≤ T.card) = Rw G x v := by
    rw [localWeight_eq, Rw]
    exact sum_congr (by ext T; simp) fun _ _ => rfl
  have h2 : ∀ u, localWeight G x (nO G v \ nb G u) (fun _ => True) = Ww G x v u := fun u => by
    rw [localWeight_eq, Ww]; simp
  rw [correctedDenominator, Ld, neighbor_eq, h1]
  simp only [closedSum_eq, closedNbhd_eq, h2]

theorem jointVacancy_eq (G : SimpleGraph V) (x : V → ℝ) (u v : V) :
    jointVacancy G x u v = be G x u v / Z G x := by
  rw [jointVacancy, expect_eq, S_ite']
  simp only [closedNbhd_eq]; rfl

theorem varianceScore_eq_uvar (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) :
    varianceScore G x c = uvar G x c / Z G x ^ 2 := by
  have hz := (Z_pos (G := G) hx).ne'
  rw [varianceScore_eq_varf hx, varf_score, uvar]
  field_simp

theorem rhs_eq (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) :
    ∑ v, x v * c v ^ 2 / correctedDenominator G x v +
      1 / 2 * ∑ v, ∑ u ∈ G.neighborFinset v, x v * x u * jointVacancy G x v u ^ 2 *
        (c v - c u) ^ 2 = rhs G x c / Z G x ^ 2 := by
  have hz := (Z_pos (G := G) hx).ne'
  have h : ∑ v, ∑ u ∈ nO G v, x v * x u * be G x v u ^ 2 * (c v - c u) ^ 2 =
      Z G x ^ 2 * ∑ v, ∑ u ∈ nO G v, x v * x u * (be G x v u / Z G x) ^ 2 * (c v - c u) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by field_simp
  simp only [correctedDenominator_eq, jointVacancy_eq, neighbor_eq]
  rw [rhs, h]
  field_simp

/-! ### The theorems -/

/-- **Every graph, every real score.** The double sum counts each edge twice. -/
theorem variance_corrected_lower_bound (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (c : V → ℝ) :
    ∑ v, x v * c v ^ 2 / correctedDenominator G x v +
      1 / 2 * ∑ v, ∑ u ∈ G.neighborFinset v, x v * x u * jointVacancy G x v u ^ 2 *
        (c v - c u) ^ 2 ≤ varianceScore G x c := by
  rw [rhs_eq G hx, varianceScore_eq_uvar G hx]
  exact div_le_div_of_nonneg_right (rhs_le G hx c) (sq_nonneg _)

/-- a component of the support which carries a nonzero score is complete. -/
theorem van_iff (G : SimpleGraph V) {x : V → ℝ} (c : V → ℝ) :
    Van G x c ↔ ∀ u v w : {v | 0 < x v}, c u ≠ 0 →
      (G.induce {v | 0 < x v}).Reachable u v → (G.induce {v | 0 < x v}).Reachable u w →
        v ≠ w → G.Adj v w := by
  constructor
  · intro h u v w hc huv huw hvw
    have hC := cmp_of_van G h u.2 hc
    have reach : ∀ a b : {v | 0 < x v}, (G.induce {v | 0 < x v}).Reachable a b →
        (a : V) ∈ nb G u → (b : V) ∈ nb G u := by
      rintro a b ⟨p⟩
      induction p with
      | nil => exact id
      | @cons a d b hadj p ih =>
        intro ha
        exact ih ((hC a ha a.2 d d.2).1 (mem_nb.2 (Or.inr hadj)))
    have hv := reach u v huv (self_mem_nb G _)
    have hw := reach u w huw (self_mem_nb G _)
    exact (mem_nb.1 ((hC v hv v.2 w w.2).2 hw)).resolve_left fun h => hvw (Subtype.ext h.symm)
  · intro h u v t hu hv ht huv hvt hut hn
    have r1 : (G.induce {v | 0 < x v}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
      SimpleGraph.Adj.reachable (by simpa using huv)
    have r2 : (G.induce {v | 0 < x v}).Reachable ⟨v, hv⟩ ⟨t, ht⟩ :=
      SimpleGraph.Adj.reachable (by simpa using hvt)
    have hne : (⟨u, hu⟩ : {v | 0 < x v}) ≠ ⟨t, ht⟩ := fun h => hut (congrArg Subtype.val h)
    constructor
    · by_contra hc
      exact hn (h ⟨u, hu⟩ ⟨u, hu⟩ ⟨t, ht⟩ hc (SimpleGraph.Reachable.refl _) (r1.trans r2) hne)
    · by_contra hc
      exact hn (h ⟨v, hv⟩ ⟨u, hu⟩ ⟨t, ht⟩ hc r1.symm r2 hne)

/-- **Equality.** It holds exactly when every component of the positive support on which `c` is not
identically zero is complete. On complete components `c` is arbitrary, and vertices of activity
zero play no role. -/
theorem variance_corrected_eq_iff (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (c : V → ℝ) :
    varianceScore G x c = ∑ v, x v * c v ^ 2 / correctedDenominator G x v +
      1 / 2 * ∑ v, ∑ u ∈ G.neighborFinset v, x v * x u * jointVacancy G x v u ^ 2 *
        (c v - c u) ^ 2 ↔
      ∀ u v w : {v | 0 < x v}, c u ≠ 0 →
        (G.induce {v | 0 < x v}).Reachable u v → (G.induce {v | 0 < x v}).Reachable u w →
          v ≠ w → G.Adj v w := by
  rw [rhs_eq G hx, varianceScore_eq_uvar G hx, ← van_iff, ← uvar_eq_iff G hx,
    div_left_inj₀ (pow_ne_zero 2 (Z_pos hx).ne')]

/-! ### Sharpness at claws -/

/-- activity `s` at `i`, `t` on `T`, zero elsewhere. -/
def starActivity (i : V) (T : Finset V) (s t : ℝ) (v : V) : ℝ :=
  if v = i then s else if v ∈ T then t else 0

section sharp
variable (G : SimpleGraph V) {i : V} {T : Finset V} (hT : ∀ j ∈ T, G.Adj i j) (hI : Indep G T)
  {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
include hT hs ht

theorem starActivity_nonneg (v : V) : 0 ≤ starActivity i T s t v := by
  rw [starActivity]; split_ifs <;> first | assumption | exact le_rfl

theorem starActivity_wt {U : Finset V} (hU : U ⊆ T) :
    wt (starActivity i T s t) U = ∏ _j ∈ U, t := by
  refine prod_congr rfl fun j hj => ?_
  have hj' := hU hj
  have : j ≠ i := fun h => G.irrefl (h ▸ hT j hj')
  simp [starActivity, this, hj']

theorem sum_starWt : ∑ U ∈ T.powerset, wt (starActivity i T s t) U = (1 + t) ^ T.card := by
  rw [sum_congr rfl fun U hU => starActivity_wt G hT hs ht (mem_powerset.1 hU), ← prod_one_add]
  simp

theorem starActivity_off {v : V} (hv : v ∉ insert i T) : starActivity i T s t v = 0 := by
  rw [mem_insert, not_or] at hv
  simp [starActivity, hv.1, hv.2]

theorem star_Zv : Zv G (starActivity i T s t) i = 1 := by
  rw [Zv, S_def, sum_eq_single ∅]
  · simp [indep_empty, wt]
  · intro I _ hI
    split_ifs with h
    · obtain ⟨v, hv⟩ := ne_empty_iff_nonempty.1 hI
      have : v ∉ insert i T := fun hvT => by
        refine disjoint_left.1 h.2 hv ?_
        rcases mem_insert.1 hvT with rfl | h'
        · exact self_mem_nb G v
        · exact mem_nb.2 (Or.inr (hT v h'))
      rw [wt, prod_eq_zero hv (starActivity_off G hT hs ht this), zero_mul]
    · rfl
  · simp

include hI in
theorem star_Z : Z G (starActivity i T s t) = s + (1 + t) ^ T.card := by
  have hi : i ∉ T := fun h => G.irrefl (hT i h)
  rw [Z, S_supported G _ (insert i T) (fun v hv => starActivity_off G hT hs ht hv),
    sum_powerset_insert hi, add_comm]
  congr 1
  · rw [sum_eq_single ∅]
    · simp [indep_single G i, wt, starActivity]
    · intro U hU hne
      obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.1 hne
      rw [ite_eq_right]
      exact fun h => h i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (hT j (mem_powerset.1 hU hj))
    · simp
  · rw [← sum_starWt G hT hs ht]
    refine sum_congr rfl fun U hU => ?_
    have : Indep G U := fun a ha b hb => hI a (mem_powerset.1 hU ha) b (mem_powerset.1 hU hb)
    simp [this]

include hI in
/-- exact variance of the indicator of the center. -/
theorem star_center_variance :
    varianceScore G (starActivity i T s t) (fun v => if v = i then 1 else 0) =
      s * (1 + t) ^ T.card / (s + (1 + t) ^ T.card) ^ 2 := by
  have hx := starActivity_nonneg G hT hs ht
  have hf : ∀ I : Finset V, (∑ v ∈ I, if v = i then (1 : ℝ) else 0) = if i ∈ I then 1 else 0 := by
    intro I; simp
  have hS : S G (starActivity i T s t) (fun _ => True) (fun I => if i ∈ I then (1 : ℝ) else 0) =
      s := by
    rw [S_ite', S_mem, star_Zv G hT hs ht]; simp [starActivity]
  rw [varianceScore_eq_uvar G hx, uvar]
  simp only [hf, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [hS, star_Z G hT hI hs ht]
  congr 1
  ring

theorem star_denominator_le : correctedDenominator G (starActivity i T s t) i ≤
    (1 + t) ^ T.card + 2 * (1 + s + T.card * t) ^ 2 := by
  set x := starActivity i T s t
  have hx : ∀ v, 0 ≤ x v := starActivity_nonneg G hT hs ht
  have hi : i ∉ T := fun h => G.irrefl (hT i h)
  have htot : ∑ v, x v = s + T.card * t := by
    rw [← sum_subset (subset_univ (insert i T))
      (fun v _ hv => starActivity_off G hT hs ht hv), sum_insert hi]
    congr 1
    · simp [starActivity]
    · rw [sum_congr rfl (g := fun _ => t) fun j hj => ?_]
      · simp
      · have : j ≠ i := fun h => hi (h ▸ hj)
        simp [starActivity, this, hj]
  have hsN : ∀ v, sN G x v ≤ s + T.card * t := fun v => htot ▸ sN_le_sum hx v
  have hk : (0 : ℝ) ≤ T.card * t := mul_nonneg (Nat.cast_nonneg _) ht
  have hR : Rw G x i ≤ (1 + t) ^ T.card := by
    rw [← sum_starWt G hT hs ht, Rw, ← sum_filter_add_sum_filter_not _ (fun U => U ⊆ T)]
    have h0 : ∑ U ∈ ((fam G (nO G i)).filter (fun U => 2 ≤ U.card)).filter (fun U => ¬ U ⊆ T),
        wt x U = 0 := by
      refine sum_eq_zero fun U hU => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hU
      obtain ⟨v, hv, hvT⟩ := not_subset.1 h2
      have hvi := mem_nO.1 ((mem_fam.1 (mem_filter.1 h1).1).1 hv)
      refine prod_eq_zero hv (starActivity_off G hT hs ht fun h => ?_)
      exact (mem_insert.1 h).elim (fun h => G.irrefl (h ▸ hvi)) hvT
    rw [h0, add_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) (fun U _ _ => wt_nonneg hx U)
    exact mem_powerset.2 (mem_filter.1 hU).2
  have h3 : ∑ j ∈ nO G i, x j * (1 + sN G x j) * (1 - 1 / Ww G x i j) ≤
      (s + T.card * t) * (1 + (s + T.card * t)) := by
    calc _ ≤ ∑ j ∈ nO G i, x j * (1 + (s + T.card * t)) := by
          refine sum_le_sum fun j _ => ?_
          have hW := one_div_nonneg.2 (zero_le_one.trans (Ww_ge_one G hx i j))
          have h1 : x j * (1 + sN G x j) ≤ x j * (1 + (s + T.card * t)) :=
            mul_le_mul_of_nonneg_left (by linarith [hsN j]) (hx j)
          have h0 : 0 ≤ x j * (1 + sN G x j) := mul_nonneg (hx j) (H_pos G hx j).le
          nlinarith [mul_nonneg h0 hW]
      _ = (∑ j ∈ nO G i, x j) * (1 + (s + T.card * t)) := by rw [sum_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          rw [← htot]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hx v
  have h4 : (1 + sN G x i) ^ 2 ≤ (1 + (s + T.card * t)) ^ 2 :=
    pow_le_pow_left₀ (H_pos G hx i).le (by linarith [hsN i]) 2
  rw [correctedDenominator_eq, Ld]
  nlinarith

end sharp

/-- **Sharpness.** Let `T` be an independent set of at least three neighbors of `i`, so that `i` is
the center of a claw. With activity `s > 0` at `i` and `t` on `T`, the variance of `1{i ∈ I}` divided
by the term `x i / correctedDenominator` tends to one as `t → ∞`. So every denominator for which the
bound holds is at least `(1 - o(1))` times the corrected one there, of order `t ^ |T|`. -/
theorem corrected_sharp_at_claw (G : SimpleGraph V) {i : V} {T : Finset V}
    (hT : ∀ j ∈ T, G.Adj i j) (hI : G.IsIndepSet (T : Set V)) (h3 : 3 ≤ T.card) {s : ℝ}
    (hs : 0 < s) :
    Filter.Tendsto (fun t => varianceScore G (starActivity i T s t) (fun v => if v = i then 1 else 0) /
      (s / correctedDenominator G (starActivity i T s t) i)) Filter.atTop (𝓝 1) := by
  have hI' := (indep_iff_isIndepSet G T).2 hI
  set C : ℝ := 1 + s + T.card with hC
  have hup : Filter.Tendsto (fun t : ℝ => 1 + 2 * C ^ 2 / (1 + t)) Filter.atTop (𝓝 1) := by
    have : Filter.Tendsto (fun t : ℝ => 2 * C ^ 2 / (1 + t)) Filter.atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop (Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id) _
    simpa using this.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    have hx := starActivity_nonneg G hT hs.le ht
    have hL : 0 < correctedDenominator G (starActivity i T s t) i := by
      rw [correctedDenominator_eq]; exact Ld_pos G hx i
    rw [le_div_iff₀ (div_pos hs hL), one_mul]
    have h := variance_corrected_lower_bound G hx (fun v => if v = i then 1 else 0)
    refine le_trans ?_ h
    have h1 : s / correctedDenominator G (starActivity i T s t) i ≤
        ∑ v, starActivity i T s t v * (if v = i then (1 : ℝ) else 0) ^ 2 /
          correctedDenominator G (starActivity i T s t) v := by
      rw [sum_eq_single_of_mem i (mem_univ i) (fun v _ hv => by simp [hv])]
      simp [starActivity]
    have h2 : 0 ≤ ∑ v, ∑ u ∈ G.neighborFinset v, starActivity i T s t v * starActivity i T s t u *
        jointVacancy G (starActivity i T s t) v u ^ 2 *
          ((if v = i then (1 : ℝ) else 0) - if u = i then 1 else 0) ^ 2 :=
      sum_nonneg fun v _ => sum_nonneg fun u _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hx v) (hx u)) (sq_nonneg _)) (sq_nonneg _)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    have hx := starActivity_nonneg G hT hs.le ht
    have hL : 0 < correctedDenominator G (starActivity i T s t) i := by
      rw [correctedDenominator_eq]; exact Ld_pos G hx i
    have hle := star_denominator_le G hT hs.le ht
    rw [star_center_variance G hT hI' hs.le ht]
    set P : ℝ := (1 + t) ^ T.card with hP
    set L := correctedDenominator G (starActivity i T s t) i with hLd
    have h1t : (1 : ℝ) ≤ 1 + t := by linarith
    have hP3 : (1 + t) ^ 3 ≤ P := pow_le_pow_right₀ h1t h3
    have hP0 : 0 < P := by positivity
    have e : s * P / (s + P) ^ 2 / (s / L) = P * L / (s + P) ^ 2 := by field_simp
    have hkC : (1 + s + T.card * t) ≤ C * (1 + t) := by
      have : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      rw [hC]; nlinarith [mul_nonneg hs.le ht]
    have hk0 : 0 ≤ 1 + s + T.card * t := by positivity
    have hsq : (1 + s + T.card * t) ^ 2 ≤ C ^ 2 * (1 + t) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hk0 hkC 2
    rw [e]
    calc P * L / (s + P) ^ 2 ≤ P * L / P ^ 2 := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact pow_le_pow_left₀ hP0.le (by linarith) 2
      _ = L / P := by field_simp
      _ ≤ (P + 2 * (C ^ 2 * (1 + t) ^ 2)) / P := by
          refine div_le_div_of_nonneg_right (hle.trans ?_) hP0.le
          linarith
      _ = 1 + 2 * C ^ 2 * (1 + t) ^ 2 / P := by field_simp
      _ ≤ 1 + 2 * C ^ 2 * (1 + t) ^ 2 / (1 + t) ^ 3 := by
          gcongr
      _ = 1 + 2 * C ^ 2 / (1 + t) := by
          have : (1 + t) ≠ 0 := by positivity
          field_simp

end HardCore
