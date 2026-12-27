import Statistics.Theorems
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A diagonal lower bound for the covariance matrix

For every graph and all activities the whole budget `B = ∑ v, x v / (1 + x(N[v]))²` fits under
the covariance matrix of the vertex indicators as a nonnegative diagonal matrix. The entries may
have to move away from their own vertices.

The proof is by separation. If no diagonal of total mass `B` worked, finitely many scores
`w₁, …, w_k` and weights `λ_i ≥ 0` would defeat all of them at once. The vector statistic
`I ↦ (√λ_i ∑_{v ∈ I} w_i v)_i` would then violate the main theorem.
-/

open Finset
open scoped Classical
open DaviesKangOccupancy

noncomputable section
namespace HardCore
universe u
variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V) {x : V → ℝ}

theorem expect_const_mul (x : V → ℝ) (a : ℝ) (f : Finset V → ℝ) :
    expect G x (fun I => a * f I) = a * expect G x f := by
  rw [expect, expect, mul_sum]; apply sum_congr rfl; intro I _; ring

theorem expect_nonneg (hx : ∀ v, 0 ≤ x v) {f : Finset V → ℝ} (hf : ∀ I, 0 ≤ f I) :
    0 ≤ expect G x f :=
  sum_nonneg fun I _ => mul_nonneg (prob_nonneg G hx I) (hf I)

theorem varianceScore_nonneg (hx : ∀ v, 0 ≤ x v) (w : V → ℝ) : 0 ≤ varianceScore G x w :=
  expect_nonneg G hx fun _ => sq_nonneg _

theorem varianceScore_smul (x : V → ℝ) (a : ℝ) (w : V → ℝ) :
    varianceScore G x (fun v => a * w v) = a ^ 2 * varianceScore G x w := by
  have h : ∀ I, score (fun v => a * w v) I = a * score w I := fun I => by
    simp only [score, mul_sum]
  have h' : score (fun v => a * w v) = fun I => a * score w I := funext h
  have h2 : ∀ I, (a * score w I - a * expect G x (score w)) ^ 2 =
      a ^ 2 * (score w I - expect G x (score w)) ^ 2 := fun I => by ring
  simp only [varianceScore, h', expect_const_mul, h2]

/-- Several scores at once: if the vectors `(w i v)_i` have length at least one, the variances
add up to at least the bound for the size. -/
theorem sum_varianceScore_lower {n : ℕ} (hx : ∀ v, 0 ≤ x v) (w : Fin n → V → ℝ)
    (hw : ∀ v, 1 ≤ ∑ i, w i v ^ 2) :
    ∑ v, x v / (1 + closedSum G x v) ^ 2 ≤ ∑ i, varianceScore G x (w i) := by
  have hpos : ∀ v, 0 < ∑ i, w i v ^ 2 := fun v => one_pos.trans_le (hw v)
  have h := variance_statistic_lower_bound G hx (f := fun I i => score (w i) I)
    (e := fun v i => w i v / √(∑ i, w i v ^ 2)) (fun v => by
      simp_rw [div_pow]
      rw [← sum_div, Real.sq_sqrt (hpos v).le, div_self (hpos v).ne']) (by
      intro v J hv _ _
      have h1 : ∀ i, w i v / √(∑ i, w i v ^ 2) * (score (w i) (insert v J) - score (w i) J) =
          w i v ^ 2 / √(∑ i, w i v ^ 2) := by
        intro i; simp only [score, sum_insert hv]; ring
      rw [sum_congr rfl (fun i _ => h1 i), ← sum_div, Real.div_sqrt]
      exact Real.one_le_sqrt.2 (hw v))
  have e1 : varianceStat G x (fun I i => score (w i) I) = ∑ i, varianceScore G x (w i) := by
    rw [varianceStat, expect]
    simp_rw [mul_sum]
    rw [sum_comm]
    rfl
  rwa [e1] at h

/-- The nonnegative diagonals of total mass `B`. -/
def budgets (V : Type u) [Fintype V] (B : ℝ) : Set (V → ℝ) := {δ | (∀ v, 0 ≤ δ v) ∧ ∑ v, δ v = B}

theorem isCompact_budgets (B : ℝ) : IsCompact (budgets V B) := by
  have hcl : IsClosed (budgets V B) := by
    have h1 : IsClosed {δ : V → ℝ | ∀ v, 0 ≤ δ v} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => B)) hcl ?_
  rintro δ ⟨h0, h1⟩
  refine ⟨fun v => h0 v, fun v => ?_⟩
  rw [← h1]
  exact single_le_sum (fun w _ => h0 w) (mem_univ v)

theorem convex_budgets (B : ℝ) : Convex ℝ (budgets V B) := by
  rintro δ ⟨h0, h1⟩ ε ⟨k0, k1⟩ a b ha hb hab
  refine ⟨fun v => ?_, ?_⟩
  · have := h0 v; have := k0 v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h1, k1]
    rw [← add_mul, hab, one_mul]

/-- One diagonal works for any finite list of scores. -/
theorem budget_finite [Nonempty V] (hx : ∀ v, 0 ≤ x v) {n : ℕ} (w : Fin n → V → ℝ) :
    ∃ δ ∈ budgets V (∑ v, x v / (1 + closedSum G x v) ^ 2),
      ∀ i, ∑ v, δ v * w i v ^ 2 ≤ varianceScore G x (w i) := by
  set B := ∑ v, x v / (1 + closedSum G x v) ^ 2 with hB
  have hB0 : 0 ≤ B := sum_nonneg fun v _ => div_nonneg (hx v) (sq_nonneg _)
  by_contra hcon
  push Not at hcon
  let φ : (V → ℝ) → (Fin n → ℝ) := fun δ i => varianceScore G x (w i) - ∑ v, δ v * w i v ^ 2
  have hφc : Continuous φ := by unfold φ; fun_prop
  have hK : IsCompact (φ '' budgets V B) := (isCompact_budgets B).image hφc
  have hKc : Convex ℝ (φ '' budgets V B) := by
    rintro _ ⟨δ, hδ, rfl⟩ _ ⟨ε, hε, rfl⟩ a b ha hb hab
    refine ⟨a • δ + b • ε, convex_budgets B hδ hε ha hb hab, ?_⟩
    funext i
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
      ← mul_sum]
    linear_combination (-varianceScore G x (w i)) * hab
  have hO : IsClosed {y : Fin n → ℝ | ∀ i, 0 ≤ y i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hOc : Convex ℝ {y : Fin n → ℝ | ∀ i, 0 ≤ y i} := by
    intro y hy z hz a b ha hb _ i
    have := hy i; have := hz i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  have hdisj : Disjoint (φ '' budgets V B) {y : Fin n → ℝ | ∀ i, 0 ≤ y i} := by
    rw [Set.disjoint_left]
    rintro _ ⟨δ, hδ, rfl⟩ hy
    obtain ⟨i, hi⟩ := hcon δ hδ
    have : 0 ≤ varianceScore G x (w i) - ∑ v, δ v * w i v ^ 2 := hy i
    linarith only [this, hi]
  obtain ⟨l, s, t, hs, hst, ht⟩ := geometric_hahn_banach_compact_closed hKc hK hOc hO hdisj
  have ht0 : t < 0 := by simpa using ht 0 (fun _ => le_rfl)
  -- the coefficients of the separating functional
  let c : Fin n → ℝ := fun i => l (Pi.single i 1)
  have hl : ∀ y, l y = ∑ i, c i * y i := by
    intro y
    have : y = ∑ i, y i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    rw [map_sum]
    apply sum_congr rfl; intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    by_contra hneg
    push Not at hneg
    have h1 := ht (Pi.single i (t / c i)) (fun j => by
      by_cases h : j = i
      · subst h; simp only [Pi.single_eq_same]; exact (div_pos_of_neg_of_neg ht0 hneg).le
      · simp [Pi.single_eq_of_ne h])
    rw [hl] at h1
    simp only [Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at h1
    rw [mul_div_cancel₀ _ hneg.ne] at h1
    exact lt_irrefl _ h1
  -- the vertex with the smallest combined square
  let M : V → ℝ := fun v => ∑ i, c i * w i v ^ 2
  have hM0 : ∀ v, 0 ≤ M v := fun v => sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  obtain ⟨v₀, -, hv₀⟩ := exists_min_image univ M univ_nonempty
  have hmem : (Pi.single v₀ B : V → ℝ) ∈ budgets V B := by
    refine ⟨fun v => ?_, by simp⟩
    by_cases h : v = v₀
    · subst h; simpa using hB0
    · simp [Pi.single_eq_of_ne h]
  have h1 := hs _ ⟨_, hmem, rfl⟩
  have h2 : l (φ (Pi.single v₀ B)) = ∑ i, c i * varianceScore G x (w i) - B * M v₀ := by
    rw [hl]
    simp only [φ, M, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_sub,
      sum_sub_distrib]
    congr 1
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have hlt : ∑ i, c i * varianceScore G x (w i) < B * M v₀ := by linarith only [h1, h2, hst, ht0]
  have hnn : 0 ≤ ∑ i, c i * varianceScore G x (w i) :=
    sum_nonneg fun i _ => mul_nonneg (hc i) (varianceScore_nonneg G hx _)
  have hMpos : 0 < M v₀ := by
    rcases (hM0 v₀).eq_or_lt with h | h
    · rw [← h, mul_zero] at hlt; exact absurd hlt (not_lt.2 hnn)
    · exact h
  have hmain := sum_varianceScore_lower G hx (fun i v => √(c i / M v₀) * w i v) (fun v => by
    have : ∀ i, (√(c i / M v₀) * w i v) ^ 2 = c i * w i v ^ 2 / M v₀ := by
      intro i; rw [mul_pow, Real.sq_sqrt (div_nonneg (hc i) hMpos.le)]; ring
    rw [sum_congr rfl (fun i _ => this i), ← sum_div, le_div_iff₀ hMpos, one_mul]
    exact hv₀ v (mem_univ v))
  have h3 : ∀ i, varianceScore G x (fun v => √(c i / M v₀) * w i v) =
      c i * varianceScore G x (w i) / M v₀ := by
    intro i
    rw [varianceScore_smul, Real.sq_sqrt (div_nonneg (hc i) hMpos.le)]; ring
  rw [sum_congr rfl (fun i _ => h3 i), ← sum_div, le_div_iff₀ hMpos] at hmain
  exact absurd hlt (not_lt.2 hmain)

/-- **Diagonal lower bound.** On every graph some nonnegative diagonal matrix with trace
`∑ v, x v / (1 + x(N[v]))²` lies below the covariance matrix of the vertex indicators. -/
theorem covariance_diagonal_lower_bound (hx : ∀ v, 0 ≤ x v) :
    ∃ δ : V → ℝ, (∀ v, 0 ≤ δ v) ∧ ∑ v, δ v = ∑ v, x v / (1 + closedSum G x v) ^ 2 ∧
      ∀ w : V → ℝ, ∑ v, δ v * w v ^ 2 ≤ varianceScore G x w := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ => 0, fun _ => le_rfl, by simp, fun w => by
      simpa using varianceScore_nonneg G hx w⟩
  set B := ∑ v, x v / (1 + closedSum G x v) ^ 2 with hB
  have hclosed : ∀ w : V → ℝ, IsClosed {δ : V → ℝ | ∑ v, δ v * w v ^ 2 ≤ varianceScore G x w} :=
    fun w => isClosed_le (by fun_prop) continuous_const
  have hne := (isCompact_budgets (V := V) B).inter_iInter_nonempty
    (fun w : V → ℝ => {δ : V → ℝ | ∑ v, δ v * w v ^ 2 ≤ varianceScore G x w}) hclosed (by
    intro s
    obtain ⟨δ, hδ, h⟩ := budget_finite G hx (fun i : Fin s.card => (s.equivFin.symm i : V → ℝ))
    refine ⟨δ, hδ, ?_⟩
    simp only [Set.mem_iInter]
    intro w hw
    have := h (s.equivFin ⟨w, hw⟩)
    simpa using this)
  obtain ⟨δ, hδ, h⟩ := hne
  simp only [Set.mem_iInter] at h
  exact ⟨δ, hδ.1, hδ.2, h⟩

end HardCore
