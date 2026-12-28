import FixedNine.Main

/-!
# Independent restatement of the degree-nine theorems

The statements below use only Mathlib notions: `degree`, `IsIndepSet`, `IsClique`, connected components
and an explicit polynomial. They are derived from the theorems in `FixedNine/Main.lean`.
`cliques_exact` shows that the polynomial counts the independent sets of a disjoint union of complete
graphs, so it is the right benchmark, and that the comparison is an equality there.
-/

open Finset Polynomial
open scoped Classical

noncomputable section

namespace AuditNine

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Independent sets with `k` vertices. -/
def a (k : ℕ) : ℕ := Fintype.card {I : Finset V // G.IsIndepSet (I : Set V) ∧ I.card = k}

/-- Number of vertices of degree `d`. -/
def n (d : ℕ) : ℕ := Fintype.card {v : V // G.degree v = d}

/-- Independent sets with `k` vertices in the union of `n d / (d + 1)` complete graphs of order `d + 1`. -/
def b (k : ℕ) : ℕ := (∏ d ∈ range (Fintype.card V), (1 + C (d + 1) * X : ℕ[X]) ^ (n G d / (d + 1))).coeff k

/-- Number of vertices in components that are not complete graphs. -/
def core : ℕ := Fintype.card {v : V // ¬ G.IsClique (G.connectedComponentMk v).supp}

variable {G}

theorem a_eq (k : ℕ) : a G k = FixedSize.numIndep G k := by
  rw [a, FixedSize.numIndep, Fintype.card_subtype]

theorem n_eq (d : ℕ) : n G d = FixedSize.degCount G (d + 1) := by
  rw [n, FixedSize.degCount, Fintype.card_subtype]
  simp only [Nat.add_right_cancel_iff]

theorem core_eq : core G = FixedSize.noncompletePart G := by
  rw [core, FixedSize.noncompletePart, Fintype.card_subtype]

theorem b_eq (k : ℕ) : b G k = (FixedSize.benchmark G).coeff k := by
  rw [b, FixedSize.benchmark, prod_range_succ']
  have h0 : FixedSize.degCount G 0 / 0 = 0 := Nat.div_zero _
  rw [h0, pow_zero, mul_one]
  refine congrArg (fun p : ℕ[X] => p.coeff k) ?_
  refine prod_congr rfl fun d _ => ?_
  rw [n_eq]

theorem divisible (h : ∀ d, d + 1 ∣ n G d) : FixedSize.Divisible G := by
  intro i
  cases i with
  | zero =>
    have : FixedSize.degCount G 0 = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ e => Nat.succ_ne_zero _ e)
    rw [this]
  | succ d => rw [← n_eq]; exact h d

/-- Every rank from 100, any order, no complete component. -/
theorem rank (h : ∀ d, d + 1 ∣ n G d) (hD : ∀ v, G.degree v ≤ 9) (hc : core G = Fintype.card V) {k : ℕ}
    (hk : 100 ≤ k) : a G k * b G (k + 1) ≤ a G (k + 1) * b G k := by
  rw [a_eq, a_eq, b_eq, b_eq]
  refine FixedSize.fixed_size_nine_of_rank (divisible h) hD (fun v => ?_) hk
  by_contra hv
  exact (Fintype.card_subtype_lt (p := fun v : V => ¬ G.IsClique (G.connectedComponentMk v).supp)
    (x := v) (not_not.2 hv)).ne hc

/-- Every rank, core of order at least 2136. -/
theorem large_core (h : ∀ d, d + 1 ∣ n G d) (hD : ∀ v, G.degree v ≤ 9) (hc : 2136 ≤ core G) (k : ℕ) :
    a G k * b G (k + 1) ≤ a G (k + 1) * b G k := by
  rw [a_eq, a_eq, b_eq, b_eq]
  exact FixedSize.fixed_size_nine_of_noncomplete (divisible h) hD (hc.trans core_eq.le) k

/-- Every rank, order at least 54189. -/
theorem large_order (h : ∀ d, d + 1 ∣ n G d) (hD : ∀ v, G.degree v ≤ 9) (hn : 54189 ≤ Fintype.card V)
    (k : ℕ) : a G k * b G (k + 1) ≤ a G (k + 1) * b G k := by
  rw [a_eq, a_eq, b_eq, b_eq]
  exact FixedSize.fixed_size_nine (divisible h) hD hn k

/-- Low ranks for closed degrees at most `D`, in the form stated in the manuscript. -/
theorem low_rank (h : ∀ d, d + 1 ∣ n G d) {D k : ℕ} (hD0 : 0 < D) (hD : ∀ v, G.degree v + 1 ≤ D)
    (hn : 2 * (k : ℝ) + 3 / 2 + √(2 * k + 1 / 4) ≤ Fintype.card V / D) :
    a G k * b G (k + 1) ≤ a G (k + 1) * b G k := by
  rw [a_eq, a_eq, b_eq, b_eq]
  obtain ⟨Δ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD0.ne'
  have r0 : (1 : ℝ) / 2 ≤ √(2 * k + 1 / 4) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have r1 : √(2 * (k : ℝ) + 1 / 4) ^ 2 = 2 * k + 1 / 4 := Real.sq_sqrt (by positivity)
  push_cast [Nat.succ_eq_add_one] at hn
  refine FixedSize.fixed_size_of_low_rank (divisible h) (Δ := Δ) (fun v => by have := hD v; omega) ?_ ?_
  · linarith
  · set W : ℝ := (Fintype.card V : ℝ) / (Δ + 1)
    set r := √(2 * (k : ℝ) + 1 / 4)
    have : 0 ≤ (W - 2 * k - 1 - 1 / 2 - r) * (W - 2 * k - 1 - 1 / 2 + r) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- If all components are complete, then `b` counts the independent sets of `G`. -/
theorem cliques_exact (h : ∀ d, d + 1 ∣ n G d) (hc : core G = 0) (k : ℕ) : a G k = b G k := by
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (divisible h).split
  have hW : IsEmpty W := Fintype.card_eq_zero_iff.1 (h6.trans (core_eq.symm.trans hc))
  obtain ⟨ι, _, s, hs, e⟩ := h2.matches
  have g : FixedSize.genA G = FixedSize.benchR (Fintype.card V + 1) (FixedSize.degCount G) := by
    rw [h7, h8]
    congr 1
    have d0 : ∀ i, FixedSize.degCount H i = 0 := fun i =>
      card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ => (hW.false v).elim)
    have r : FixedSize.benchR (Fintype.card W + 1) (FixedSize.degCount H) = 1 := by
      rw [FixedSize.benchR]
      exact prod_eq_one fun i _ => by rw [d0, Nat.zero_div, pow_zero]
    rw [r]
    ext j
    rw [FixedSize.genA_coeff, ← FixedSize.numIndep_eq, FixedSize.numIndep, coeff_one]
    have u1 : (univ : Finset (Finset W)) = {∅} := by
      ext I; simp only [mem_univ, mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty I
    rw [u1]
    by_cases hj : j = 0
    · subst hj; simp [filter_singleton]
    · rw [ite_eq_right hj]; simp [filter_singleton, Ne.symm hj]
  rw [a_eq, b_eq]
  have := congrArg (fun p : ℝ[X] => p.coeff k) g
  rw [FixedSize.genA_coeff, ← FixedSize.numIndep_eq, ← FixedSize.benchmark_coeff] at this
  exact_mod_cast this

end AuditNine

#print axioms AuditNine.rank
#print axioms AuditNine.large_core
#print axioms AuditNine.large_order
#print axioms AuditNine.low_rank
#print axioms AuditNine.cliques_exact
