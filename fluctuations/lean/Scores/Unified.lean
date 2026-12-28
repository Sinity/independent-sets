import Scores.Main

/-!
# One bound for all graphs and all real scores

On a component without a claw the denominator is `(1 + x(N[v])) ^ 2`. On a component with a claw it
is the corrected denominator. The equality cases are the same as for claw-free graphs, so this
contains the claw-free theorem.
-/

open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ}

theorem Ld_part {A : Finset V} (hA : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A) (x : V → ℝ) {v : V}
    (hv : v ∈ A) : Ld G (part A x) v = Ld G x v := by
  have hn : nO G v ⊆ A := fun u hu => hA v hv u (mem_nO.1 hu)
  have hw : ∀ T ⊆ A, wt (part A x) T = wt x T := fun T hT =>
    prod_congr rfl fun u hu => by simp [part, hT hu]
  have h1 : Rw G (part A x) v = Rw G x v := sum_congr rfl fun T hT =>
    hw T ((mem_fam.1 (mem_filter.1 hT).1).1.trans hn)
  have h2 : ∀ j, Ww G (part A x) v j = Ww G x v j := fun j => sum_congr rfl fun T hT =>
    hw T ((mem_fam.1 hT).1.trans (sdiff_subset.trans hn))
  rw [Ld, Ld, split_sN hA x hv, h1]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [split_sN hA x (hn hj), h2]
  simp [part, hn hj]

/-- the mixed right side. -/
def mix (G : SimpleGraph V) (A : Finset V) (c x : V → ℝ) : ℝ :=
  ∑ v, x v * c v ^ 2 / (if v ∈ A then (1 + sN G x v) ^ 2 else Ld G x v)

theorem varf_uvar (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) :
    varf (wscore c) G x = uvar G x c / Z G x ^ 2 := by
  have hz := (Z_pos (G := G) hx).ne'
  rw [varf_score, uvar]
  field_simp

theorem corrected_part (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) :
    ∑ v, x v * c v ^ 2 / Ld G x v ≤ varf (wscore c) G x ∧
      (varf (wscore c) G x = ∑ v, x v * c v ^ 2 / Ld G x v → Rule G c x) := by
  have hZ := Z_pos (G := G) hx
  have h := rhs_le G hx c
  have he : ∀ i, ∀ j ∈ nO G i, 0 ≤ x i * x j * be G x i j ^ 2 * (c i - c j) ^ 2 := fun i j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hx i) (hx j)) (sq_nonneg _)) (sq_nonneg _)
  have hE : 0 ≤ ∑ i, ∑ j ∈ nO G i, x i * x j * be G x i j ^ 2 * (c i - c j) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg (he i)
  rw [varf_uvar hx]
  constructor
  · rw [le_div_iff₀ (pow_pos hZ 2)]
    rw [rhs] at h; linarith
  · intro h0
    rw [div_eq_iff (pow_pos hZ 2).ne'] at h0
    have h1 : ∑ i, ∑ j ∈ nO G i, x i * x j * be G x i j ^ 2 * (c i - c j) ^ 2 = 0 := by
      rw [rhs] at h; exact le_antisymm (by linarith) hE
    have h2 : uvar G x c = rhs G x c := by rw [rhs, h1, h0]; ring
    refine ⟨fun u v hu hv huv => ?_, fun u v t hu hv ht huv hvt hut hn =>
      (van_of_eq G hx h2 u v t hu hv ht huv hvt hut hn).2⟩
    have h3 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg (he i)).1 h1 u (mem_univ u)
    have h4 := (sum_eq_zero_iff_of_nonneg (he u)).1 h3 v (mem_nO.2 huv)
    have hb : 0 < be G x u v := lt_of_lt_of_le one_pos (one_le_av G hx _)
    have h5 : (c u - c v) ^ 2 = 0 :=
      (mul_eq_zero.1 h4).resolve_left (mul_pos (mul_pos hu hv) (pow_pos hb 2)).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)

theorem unified {A : Finset V} (hA : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A)
    (hC : ∀ c ∈ A, ∀ a b d, G.Adj c a → G.Adj c b → G.Adj c d → a ≠ b → a ≠ d → b ≠ d →
      G.Adj a b ∨ G.Adj a d ∨ G.Adj b d) (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) :
    mix G A c x ≤ varf (wscore c) G x ∧ (varf (wscore c) G x = mix G A c x ↔ Rule G c x) := by
  have pp := part_nonneg A hx
  have pq := part_nonneg Aᶜ hx
  have hB := compl_closed hA
  have g1 : Good G c (part A x) := by
    apply good_of_support G c pp
    refine good_clawFree ?_ _ (fun v => (HardCore.inc_pos v).le)
    intro u a b d h1 h2 h3 h4 h5 h6
    have hu : (u : V) ∈ A := by
      by_contra hn
      have := u.2
      simp [part, hn] at this
    exact hC u hu a b d h1 h2 h3 (fun h => h4 (Subtype.ext h)) (fun h => h5 (Subtype.ext h))
      (fun h => h6 (Subtype.ext h))
  obtain ⟨g2, g2'⟩ := corrected_part (G := G) pq c
  have hvar : varf (wscore c) G x = varf (wscore c) G (part A x) + varf (wscore c) G (part Aᶜ x) := by
    have h1 := split_gw hA c hx
    have h2 := split_vbw hA c x
    simp only [gw] at h1
    linarith
  have hmix : mix G A c x = vbw G c (part A x) +
      ∑ v, part Aᶜ x v * c v ^ 2 / Ld G (part Aᶜ x) v := by
    rw [mix, vbw, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ A
    · have e1 : part A x v = x v := by simp [part, hv]
      have e2 : part Aᶜ x v = 0 := by simp [part, hv]
      rw [split_sN hA x hv, e1, e2, ite_eq_left hv]; ring
    · have e1 : part A x v = 0 := by simp [part, hv]
      have e2 : part Aᶜ x v = x v := by simp [part, hv]
      rw [Ld_part hB x (mem_compl.2 hv), e1, e2, ite_eq_right hv]; ring
  have g1' := g1.1
  rw [gw] at g1'
  refine ⟨by rw [hvar, hmix]; linarith, fun h => ?_, fun h => ?_⟩
  · -- equality on both parts
    rw [hvar, hmix] at h
    have r1 := g1.2 (by rw [gw]; linarith)
    have r2 := g2' (by linarith)
    have pA : ∀ v, 0 < x v → v ∈ A → 0 < part A x v := fun v h hv => by simpa [part, hv] using h
    have pB : ∀ v, 0 < x v → v ∈ Aᶜ → 0 < part Aᶜ x v := fun v h hv => by
      rw [mem_compl] at hv; simpa [part, hv] using h
    constructor
    · intro u v hu hv huv
      by_cases h : u ∈ A
      · exact r1.1 u v (pA u hu h) (pA v hv (hA u h v huv)) huv
      · have h := mem_compl.2 h
        exact r2.1 u v (pB u hu h) (pB v hv (hB u h v huv)) huv
    · intro u v t hu hv ht huv hvt hut hn
      by_cases h : u ∈ A
      · have h' := hA u h v huv
        exact r1.2 u v t (pA u hu h) (pA v hv h') (pA t ht (hA v h' t hvt)) huv hvt hut hn
      · have h := mem_compl.2 h
        have h' := hB u h v huv
        exact r2.2 u v t (pB u hu h) (pB v hv h') (pB t ht (hB v h' t hvt)) huv hvt hut hn
  · have h0 : gw G c x = 0 := by
      rw [gw_transport G (HardCore.inc x) c x (HardCore.off_support hx)]
      exact eq_of_rule_pos HardCore.inc_pos
        ⟨fun u v hu hv huv => h.1 u v hu hv huv, fun u v t hu hv ht huv hvt hut hn =>
          h.2 u v t hu hv ht huv hvt (fun h' => hut (Subtype.ext h')) hn⟩
    have hVan : Van G x c := fun u v t hu hv ht huv hvt hut hn => by
      have := h.2 u v t hu hv ht huv hvt hut hn
      exact ⟨(h.1 u v hu hv huv).trans this, this⟩
    rw [gw, sub_eq_zero] at h0
    rw [h0, vbw, mix]
    refine sum_congr rfl fun v _ => ?_
    split_ifs
    · rfl
    · rcases (hx v).eq_or_lt with h1 | h1
      · simp [← h1]
      · by_cases hcv : c v = 0
        · simp [hcv]
        · rw [(cmp_of_van G hVan h1 hcv).Ld_eq hx]

end DaviesKangOccupancy

open DaviesKangOccupancy
namespace HardCore
universe u
variable {V : Type u} [Fintype V]

/-- the component of `v` in `G` contains an induced claw. -/
def ComponentHasClaw (G : SimpleGraph V) (v : V) : Prop :=
  ∃ c a b d, G.Reachable v c ∧ G.Adj c a ∧ G.Adj c b ∧ G.Adj c d ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    ¬ G.Adj a b ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

/-- `H v ^ 2` on claw-free components, the corrected denominator on the others. -/
def scoreDenominator (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ :=
  if ComponentHasClaw G v then correctedDenominator G x v else (1 + closedSum G x v) ^ 2

theorem scoreDenominator_of_clawFree {G : SimpleGraph V} (hG : ClawFree G) (x : V → ℝ) (v : V) :
    scoreDenominator G x v = (1 + closedSum G x v) ^ 2 := by
  refine ite_eq_right ?_
  rintro ⟨c, a, b, d, -, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rcases hG c a b d h1 h2 h3 h4 h5 h6 with h | h | h
  · exact h7 h
  · exact h8 h
  · exact h9 h

theorem rule_iff (G : SimpleGraph V) (x w : V → ℝ) :
    Rule G w x ↔ ∀ u v : {v | 0 < x v}, (G.induce {v | 0 < x v}).Reachable u v →
        w u = w v ∧ (w u ≠ 0 → u ≠ v → G.Adj u v) := by
  constructor
  · rintro ⟨r1, r2⟩ u v ⟨p⟩
    induction p with
    | nil => exact ⟨rfl, fun _ h => (h rfl).elim⟩
    | @cons u a v hadj p ih =>
      have hua : w u = w a := r1 u a u.2 a.2 hadj
      refine ⟨hua.trans ih.1, fun hw huv => ?_⟩
      by_cases hav : a = v
      · subst hav; exact hadj
      · by_contra hn
        have := r2 u a v u.2 a.2 v.2 hadj (ih.2 (by rwa [← hua]) hav)
          (fun h => huv (Subtype.ext h)) hn
        exact hw (hua.trans this)
  · intro H
    have adj : ∀ (u v : V) (hu : 0 < x u) (hv : 0 < x v), G.Adj u v →
        (G.induce {v | 0 < x v}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := fun u v hu hv huv =>
      SimpleGraph.Adj.reachable (by simpa using huv)
    constructor
    · intro u v hu hv huv
      exact (H ⟨u, hu⟩ ⟨v, hv⟩ (adj u v hu hv huv)).1
    · intro u v t hu hv ht huv hvt hut hn
      by_contra hw
      have h1 := (H ⟨u, hu⟩ ⟨v, hv⟩ (adj u v hu hv huv)).1
      have h2 := (H ⟨u, hu⟩ ⟨t, ht⟩ ((adj u v hu hv huv).trans (adj v t hv ht hvt))).2
      exact hn (h2 (by rw [h1]; exact hw) (fun h => hut (congrArg Subtype.val h)))

theorem score_bound_and_equality (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (w : V → ℝ) :
    ∑ v, x v * w v ^ 2 / scoreDenominator G x v ≤ varianceScore G x w ∧
      (varianceScore G x w = ∑ v, x v * w v ^ 2 / scoreDenominator G x v ↔ Rule G w x) := by
  let A : Finset V := univ.filter fun v => ¬ ComponentHasClaw G v
  have hA : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A := by
    intro u hu v huv
    simp only [A, mem_filter, mem_univ, true_and] at hu ⊢
    rintro ⟨c, a, b, d, hr, h⟩
    exact hu ⟨c, a, b, d, huv.reachable.trans hr, h⟩
  have hC : ∀ c ∈ A, ∀ a b d, G.Adj c a → G.Adj c b → G.Adj c d → a ≠ b → a ≠ d → b ≠ d →
      G.Adj a b ∨ G.Adj a d ∨ G.Adj b d := by
    intro c hc a b d h1 h2 h3 h4 h5 h6
    simp only [A, mem_filter, mem_univ, true_and] at hc
    by_contra hn
    rw [not_or, not_or] at hn
    exact hc ⟨c, a, b, d, SimpleGraph.Reachable.refl _, h1, h2, h3, h4, h5, h6, hn.1, hn.2.1, hn.2.2⟩
  have hm : ∑ v, x v * w v ^ 2 / scoreDenominator G x v = mix G A w x := by
    refine sum_congr rfl fun v _ => ?_
    by_cases h : ComponentHasClaw G v <;>
      simp [scoreDenominator, A, h, correctedDenominator_eq, closedSum_eq]
  rw [varianceScore_eq_varf hx, hm]
  exact unified hA hC hx w

/-- **Every graph, every real score**, with the claw-free bound on every component without a claw. -/
theorem variance_allGraphs_lower_bound (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (w : V → ℝ) :
    ∑ v, x v * w v ^ 2 / scoreDenominator G x v ≤ varianceScore G x w :=
  (score_bound_and_equality G hx w).1

/-- **Equality**, by the same rule as on claw-free graphs: on every component of the positive support
`w` is constant, and if it is not zero there, the component is complete. -/
theorem variance_allGraphs_eq_iff (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (w : V → ℝ) :
    varianceScore G x w = ∑ v, x v * w v ^ 2 / scoreDenominator G x v ↔
      ∀ u v : {v | 0 < x v}, (G.induce {v | 0 < x v}).Reachable u v →
        w u = w v ∧ (w u ≠ 0 → u ≠ v → G.Adj u v) :=
  (score_bound_and_equality G hx w).2.trans (rule_iff G x w)

end HardCore
