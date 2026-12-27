import Statistics.Theorems

/-!
# Insertions controlled only on part of the graph

Suppose only the vertices of a set `W` have unit insertions, and `f` is otherwise arbitrary. The
bound then holds with the sum restricted to the vertices whose closed neighborhood lies in `W`.
The proof conditions on the chosen vertices outside `W`.
-/

open Finset
open scoped Classical
open DaviesKangOccupancy

noncomputable section
namespace HardCore
universe u
variable {V : Type u} [Fintype V] {ι : Type} [Fintype ι]
variable (G : SimpleGraph V) {x : V → ℝ}

/-- Activities in `W` after the set `J` has been chosen outside `W`. -/
def given (G : SimpleGraph V) (x : V → ℝ) (W J : Finset V) (v : V) : ℝ :=
  if v ∈ W ∧ ∀ u ∈ J, ¬ G.Adj u v then x v else 0

theorem S_given (x : V → ℝ) (W : Finset V) (φ : Finset V → ℝ) :
    S G x (fun _ => True) φ = ∑ J ∈ (Wᶜ).powerset,
      if Indep G J then wt x J * S G (given G x W J) (fun _ => True) (fun K => φ (J ∪ K))
      else 0 := by
  have inner : ∀ J ∈ (Wᶜ).powerset,
      (if Indep G J then wt x J * S G (given G x W J) (fun _ => True) (fun K => φ (J ∪ K))
        else 0) =
      ∑ K ∈ W.powerset, if Indep G (J ∪ K) then wt x (J ∪ K) * φ (J ∪ K) else 0 := by
    intro J hJ
    have hJW : Disjoint J W := by
      rw [disjoint_left]; intro v hv
      exact mem_compl.1 (mem_powerset.1 hJ hv)
    by_cases hI : Indep G J
    · rw [ite_eq_left hI, S_def, mul_sum]
      symm
      rw [← sum_subset (subset_univ W.powerset)]
      · apply sum_congr rfl
        intro K hK
        have hdis : Disjoint J K := disjoint_of_subset_right (mem_powerset.1 hK) hJW
        have hwt : wt x (J ∪ K) = wt x J * wt x K := by rw [wt, prod_union hdis]; rfl
        by_cases hc : ∀ v ∈ K, ∀ u ∈ J, ¬ G.Adj u v
        · have h1 : wt (given G x W J) K = wt x K := by
            apply prod_congr rfl
            intro v hv
            rw [given, ite_eq_left ⟨mem_powerset.1 hK hv, hc v hv⟩]
          have h2 : Indep G (J ∪ K) ↔ Indep G K := by
            constructor
            · intro h a ha b hb; exact h a (mem_union_right _ ha) b (mem_union_right _ hb)
            · intro h a ha b hb hab
              rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
              · exact hI a ha b hb hab
              · exact hc b hb a ha hab
              · exact hc a ha b hb hab.symm
              · exact h a ha b hb hab
          by_cases h3 : Indep G K
          · simp only [h2, h3, ite_true, and_true, h1, hwt]; ring
          · simp only [h2, h3, ite_false, false_and, mul_zero]
        · push Not at hc
          obtain ⟨v, hv, u, hu, huv⟩ := hc
          have h1 : wt (given G x W J) K = 0 := by
            refine prod_eq_zero hv ?_
            rw [given, ite_eq_right]
            exact fun h => h.2 u hu huv
          have h2 : ¬ Indep G (J ∪ K) := fun h =>
            h u (mem_union_left _ hu) v (mem_union_right _ hv) huv
          simp [h1, h2]
      · intro K _ hK
        rw [mem_powerset, not_subset] at hK
        obtain ⟨v, hv, hvW⟩ := hK
        have : wt (given G x W J) K = 0 := by
          refine prod_eq_zero hv ?_
          rw [given, ite_eq_right]
          exact fun h => hvW h.1
        simp [this]
    · rw [ite_eq_right hI]
      symm
      apply sum_eq_zero
      intro K _
      rw [ite_eq_right]
      exact fun h => hI fun a ha b hb => h a (mem_union_left _ ha) b (mem_union_left _ hb)
  rw [sum_congr rfl inner, ← sum_product', S_def]
  simp only [and_true]
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun I _ => (I ∩ Wᶜ, I ∩ W)) (fun _ _ => mem_univ _)
    (fun I _ => ?_) (fun p hp => ?_) (fun I _ => ?_) (fun _ _ => rfl)
  · exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_powerset] at h1 h2
    ext v
    · simp only [mem_inter, mem_union, mem_compl]
      constructor
      · rintro ⟨h | h, hW⟩
        · exact h
        · exact absurd (h2 h) hW
      · intro h; exact ⟨Or.inl h, mem_compl.1 (h1 h)⟩
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hW⟩
        · exact absurd hW (mem_compl.1 (h1 h))
        · exact h
      · intro h; exact ⟨Or.inr h, h2 h⟩
  · ext v
    simp only [mem_union, mem_inter, mem_compl]
    tauto

/-- **Local form.** If only the vertices of `W` have unit insertions, the bound holds with the sum
over the vertices whose closed neighborhood is contained in `W`. -/
theorem variance_local_lower_bound (hx : ∀ v, 0 ≤ x v) (W : Finset V) {f : Finset V → ι → ℝ}
    {e : V → ι → ℝ} (he : ∀ v, ∑ c, e v c ^ 2 ≤ 1)
    (hf : ∀ v ∈ W, ∀ J, v ∉ J → G.IsIndepSet ((insert v J : Finset V) : Set V) →
      (∀ u ∈ insert v J, 0 < x u) → 1 ≤ ∑ c, e v c * (f (insert v J) c - f J c)) :
    ∑ v ∈ univ.filter (fun v => v ∈ W ∧ ∀ u, G.Adj v u → u ∈ W),
      x v / (1 + closedSum G x v) ^ 2 ≤ varianceStat G x f := by
  set A := univ.filter (fun v => v ∈ W ∧ ∀ u, G.Adj v u → u ∈ W) with hA
  set b := ∑ v ∈ A, x v / (1 + closedSum G x v) ^ 2 with hb
  have hy : ∀ J v, 0 ≤ given G x W J v := by
    intro J v; unfold given; split_ifs
    · exact hx v
    · exact le_rfl
  have hyx : ∀ J v, given G x W J v ≤ x v := by
    intro J v; unfold given; split_ifs
    · exact le_rfl
    · exact hx v
  -- the conditional laws satisfy the main theorem
  have cond : ∀ J ∈ (Wᶜ).powerset, Indep G J → (∀ v ∈ J, 0 < x v) →
      b ≤ varf (fun K => f (J ∪ K)) G (given G x W J) := by
    intro J hJ hI hJpos
    rw [mem_powerset] at hJ
    have h := variance_statistic_lower_bound G (hy J) (f := fun K => f (J ∪ K)) he (by
      intro v K hv hK hpos
      have hin : ∀ u ∈ insert v K, u ∈ W ∧ (∀ t ∈ J, ¬ G.Adj t u) ∧ 0 < x u := by
        intro u hu
        have h0 := hpos u hu
        unfold given at h0
        split_ifs at h0 with h1
        · exact ⟨h1.1, h1.2, h0⟩
        · exact absurd h0 (lt_irrefl _)
      have hvW := (hin v (mem_insert_self _ _)).1
      have hvJ : v ∉ J := fun h => mem_compl.1 (hJ h) hvW
      have e1 : J ∪ insert v K = insert v (J ∪ K) := union_insert _ _ _
      have h2 := hf v hvW (J ∪ K) (by simp [hv, hvJ]) (by
        rw [← indep_iff_isIndepSet] at hK ⊢
        rw [← e1]
        intro s hs t ht hst
        rcases mem_union.1 hs with hs | hs <;> rcases mem_union.1 ht with ht | ht
        · exact hI s hs t ht hst
        · exact (hin t ht).2.1 s hs hst
        · exact (hin s hs).2.1 t ht hst.symm
        · exact hK s hs t ht hst) (by
        intro u hu
        rw [← e1] at hu
        rcases mem_union.1 hu with hu | hu
        · exact hJpos u hu
        · exact (hin u hu).2.2)
      simpa only [e1] using h2)
    rw [varianceStat_eq G (hy J)] at h
    refine le_trans ?_ h
    rw [hb]
    refine le_trans (sum_le_sum fun v hv => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      fun v _ _ => div_nonneg (hy J v) (sq_nonneg _))
    obtain ⟨hvW, hvN⟩ := (mem_filter.1 hv).2
    have h1 : given G x W J v = x v := by
      rw [given, ite_eq_left]
      exact ⟨hvW, fun u hu huv => mem_compl.1 (hJ hu) (hvN u huv.symm)⟩
    have h2 : closedSum G (given G x W J) v ≤ closedSum G x v := by
      rw [closedSum_eq, closedSum_eq]; exact sum_le_sum fun u _ => hyx J u
    have h3 : 0 ≤ closedSum G (given G x W J) v := by
      rw [closedSum_eq]; exact sN_nonneg (hy J) v
    rw [h1]
    apply div_le_div_of_nonneg_left (hx v) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [h2]) 2
  -- averaging the conditional variances
  rw [varianceStat_eq G hx]
  have hZ := Z_pos (G := G) hx
  let p : Finset V → ℝ := fun J => if Indep G J then wt x J * Z G (given G x W J) else 0
  have hp : ∀ J, 0 ≤ p J := by
    intro J; simp only [p]; split_ifs
    · exact mul_nonneg (wt_nonneg hx J) (Z_pos (hy J)).le
    · exact le_rfl
  have hsum : ∀ φ : Finset V → ℝ, S G x (fun _ => True) φ = ∑ J ∈ (Wᶜ).powerset,
      p J * (S G (given G x W J) (fun _ => True) (fun K => φ (J ∪ K)) / Z G (given G x W J)) := by
    intro φ
    rw [S_given G x W φ]
    apply sum_congr rfl; intro J _
    have := (Z_pos (G := G) (hy J)).ne'
    simp only [p]; split_ifs
    · field_simp
    · ring
  have hpZ : ∑ J ∈ (Wᶜ).powerset, p J = Z G x := by
    rw [Z, hsum]
    apply sum_congr rfl; intro J _
    rw [← Z, div_self (Z_pos (G := G) (hy J)).ne', mul_one]
  have hterm : ∀ J ∈ (Wᶜ).powerset,
      p J * b ≤ p J * varf (fun K => f (J ∪ K)) G (given G x W J) := by
    intro J hJ
    by_cases hI : Indep G J
    · by_cases hpos : ∀ v ∈ J, 0 < x v
      · exact mul_le_mul_of_nonneg_left (cond J hJ hI hpos) (hp J)
      · push Not at hpos
        obtain ⟨v, hv, h0⟩ := hpos
        have : p J = 0 := by
          simp only [p]
          rw [wt, prod_eq_zero hv (le_antisymm h0 (hx v)), zero_mul, ite_self]
        rw [this, zero_mul, zero_mul]
    · have : p J = 0 := by simp only [p]; rw [ite_eq_right hI]
      rw [this, zero_mul, zero_mul]
  have hcoord : ∀ c, ∑ J ∈ (Wᶜ).powerset, p J *
        (S G (given G x W J) (fun _ => True) (fun K => f (J ∪ K) c ^ 2) / Z G (given G x W J) -
          mf (fun K => f (J ∪ K)) G (given G x W J) c ^ 2) ≤
      Z G x * (S G x (fun _ => True) (fun I => f I c ^ 2) / Z G x - mf f G x c ^ 2) := by
    intro c
    set m : Finset V → ℝ := fun J => mf (fun K => f (J ∪ K)) G (given G x W J) c with hm
    set μ := mf f G x c with hμ
    have h1 : S G x (fun _ => True) (fun I => f I c) = ∑ J ∈ (Wᶜ).powerset, p J * m J :=
      hsum fun I => f I c
    have h2 : ∑ J ∈ (Wᶜ).powerset, p J * m J = μ * Z G x := by
      rw [← h1, hμ, mf, div_mul_cancel₀ _ hZ.ne']
    have h3 : 0 ≤ ∑ J ∈ (Wᶜ).powerset, p J * (m J - μ) ^ 2 :=
      sum_nonneg fun J _ => mul_nonneg (hp J) (sq_nonneg _)
    have h4 : ∑ J ∈ (Wᶜ).powerset, p J * (m J - μ) ^ 2 =
        ∑ J ∈ (Wᶜ).powerset, p J * m J ^ 2 - 2 * μ * ∑ J ∈ (Wᶜ).powerset, p J * m J +
          μ ^ 2 * ∑ J ∈ (Wᶜ).powerset, p J := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro J _; ring
    rw [h2, hpZ] at h4
    have h5 : Z G x * (S G x (fun _ => True) (fun I => f I c ^ 2) / Z G x - μ ^ 2) =
        S G x (fun _ => True) (fun I => f I c ^ 2) - μ ^ 2 * Z G x := by field_simp
    rw [h5, hsum fun I => f I c ^ 2]
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    linarith only [h3, h4]
  apply le_of_mul_le_mul_left _ hZ
  calc Z G x * b = ∑ J ∈ (Wᶜ).powerset, p J * b := by rw [← sum_mul, hpZ]
    _ ≤ ∑ J ∈ (Wᶜ).powerset, p J * varf (fun K => f (J ∪ K)) G (given G x W J) := sum_le_sum hterm
    _ = ∑ c, ∑ J ∈ (Wᶜ).powerset, p J *
        (S G (given G x W J) (fun _ => True) (fun K => f (J ∪ K) c ^ 2) / Z G (given G x W J) -
          mf (fun K => f (J ∪ K)) G (given G x W J) c ^ 2) := by
      rw [sum_comm]
      apply sum_congr rfl; intro J _
      rw [varf, mul_sum]
    _ ≤ ∑ c, Z G x * (S G x (fun _ => True) (fun I => f I c ^ 2) / Z G x - mf f G x c ^ 2) :=
      sum_le_sum fun c _ => hcoord c
    _ = Z G x * varf f G x := by rw [varf, mul_sum]

end HardCore
