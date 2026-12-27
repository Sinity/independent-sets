import FixedSize.TwoDegrees

/-!
# Disjoint paths with three vertices

The graph `threePaths N` consists of `N` disjoint paths with three vertices. It is divisible if and
only if `3 ∣ N`, and none of its components is complete.
-/

open Finset Polynomial
open scoped Classical

noncomputable section

namespace FixedSize

/-- `N` disjoint paths with three vertices. The vertex `(a, 1)` is the centre of the path `a`. -/
def threePaths (N : ℕ) : SimpleGraph (Fin N × Fin 3) where
  Adj p q := p.1 = q.1 ∧ (p.2 = 1 ↔ q.2 ≠ 1)
  symm := ⟨fun p q h => ⟨h.1.symm, by have := h.2; tauto⟩⟩
  loopless := ⟨fun p h => by have := h.2; tauto⟩

variable (N : ℕ)

theorem threePaths_adj (p q : Fin N × Fin 3) :
    (threePaths N).Adj p q ↔ p.1 = q.1 ∧ (p.2 = 1 ↔ q.2 ≠ 1) := Iff.rfl

theorem threePaths_degree (p : Fin N × Fin 3) :
    (threePaths N).degree p = if p.2 = 1 then 2 else 1 := by
  obtain ⟨a, i⟩ := p
  have e : (threePaths N).neighborFinset (a, i) =
      (univ.filter fun j : Fin 3 => i = 1 ↔ j ≠ 1).image fun j => (a, j) := by
    ext ⟨b, j⟩
    rw [SimpleGraph.mem_neighborFinset, threePaths_adj]
    simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨j, h, rfl, rfl⟩
    · rintro ⟨j', h, rfl, rfl⟩; exact ⟨rfl, h⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, e,
    card_image_of_injective _ fun x y h => (Prod.mk.inj h).2]
  have c : ∀ i : Fin 3, (univ.filter fun j : Fin 3 => i = 1 ↔ j ≠ 1).card =
      if i = 1 then 2 else 1 := by decide
  exact c i

theorem threePaths_count (i : ℕ) :
    degCount (threePaths N) i = if i = 2 then 2 * N else if i = 3 then N else 0 := by
  have e : (univ.filter fun p : Fin N × Fin 3 => (threePaths N).degree p + 1 = i) =
      univ ×ˢ univ.filter fun j : Fin 3 => (if j = 1 then 2 else 1) + 1 = i := by
    ext ⟨a, j⟩; simp [threePaths_degree]
  rw [degCount, e, card_product, card_univ, Fintype.card_fin, card_filter, Fin.sum_univ_three]
  by_cases h2 : i = 2
  · subst h2; norm_num; ring
  by_cases h3 : i = 3
  · subst h3; norm_num
  · simp [h2, h3, Ne.symm h2, Ne.symm h3]

theorem threePaths_divisible (h : 3 ∣ N) : Divisible (threePaths N) := by
  intro i
  rw [threePaths_count]
  split_ifs with h2 h3
  · subst h2; exact dvd_mul_right 2 N
  · subst h3; exact h
  · exact dvd_zero i

theorem threePaths_noncomplete : noncompletePart (threePaths N) = 3 * N := by
  have : ∀ p : Fin N × Fin 3, OnPath (threePaths N) p := by
    rintro ⟨a, i⟩
    refine ⟨(a, 0), (a, 1), (a, 2), by simp, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ?_, ?_⟩
    · rintro ⟨_, h⟩; simp at h
    · fin_cases i <;> simp
  rw [noncompletePart, filter_true_of_mem fun p _ => (onPath_iff p).1 (this p)]
  simp [mul_comm]

/-- The benchmark consists of `N` edges and `N / 3` triangles. -/
theorem threePaths_benchmark (hN : 0 < N) :
    benchmark (threePaths N) = (1 + 2 * X) ^ N * (1 + 3 * X) ^ (N / 3) := by
  have hsub : ({2, 3} : Finset ℕ) ⊆ range (Fintype.card (Fin N × Fin 3) + 1) := by
    intro i hi
    have : Fintype.card (Fin N × Fin 3) = N * 3 := by simp
    rw [mem_range, this]
    simp only [mem_insert, mem_singleton] at hi
    omega
  rw [benchmark, ← prod_subset hsub fun i _ hi => by
    simp only [mem_insert, mem_singleton, not_or] at hi
    rw [threePaths_count, ite_eq_right hi.1, ite_eq_right hi.2, Nat.zero_div, pow_zero]]
  rw [prod_pair (by norm_num), threePaths_count, threePaths_count]
  norm_num

/-- The comparison for disjoint paths, for every order. -/
theorem threePaths_fixed_size (h : 3 ∣ N) (k : ℕ) :
    numIndep (threePaths N) k * ((1 + 2 * X) ^ N * (1 + 3 * X) ^ (N / 3) : ℕ[X]).coeff (k + 1) ≤
    numIndep (threePaths N) (k + 1) * ((1 + 2 * X) ^ N * (1 + 3 * X) ^ (N / 3) : ℕ[X]).coeff k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [coeff_one]
  rw [← threePaths_benchmark N hN]
  refine two_degrees (threePaths_divisible N h) (A := 2) (B := 3) (by norm_num) (by norm_num)
    (fun p _ => ?_) k
  rw [threePaths_degree]; split_ifs <;> simp

end FixedSize
