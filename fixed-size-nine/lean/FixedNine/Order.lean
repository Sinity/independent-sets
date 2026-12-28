import FixedSize.Main

/-!
# From noncomplete parts to all large orders

If the comparison holds whenever the noncomplete components have at least `M` vertices, then it holds
for all sufficiently large orders. This is the argument of `fixed_size` for any maximum degree.
-/

open Finset DaviesKangOccupancy Polynomial
open scoped Classical

noncomputable section

namespace FixedSize

universe u
/-- One threshold for all graphs on fewer than `M` vertices and all complete graphs of order below
`D`. -/
theorem uniform_threshold_of (M D : ℕ) : ∃ R, ∀ n < M, ∀ (H : SimpleGraph (Fin n)), ∀ s₀ : ℕ,
    s₀ < D → ∀ r ≥ R, NoComplete H → Divisible H → 0 < s₀ → Good (lin (s₀ : ℝ) ^ r * genA H)
      (lin (s₀ : ℝ) ^ r * benchR (Fintype.card (Fin n) + 1) (degCount H)) := by
  choose f hf using fun (q : (Σ n : Fin M, SimpleGraph (Fin n)) × Fin D) =>
    core_threshold q.1.2 q.2
  obtain ⟨R, hR⟩ := (Set.finite_range f).bddAbove
  refine ⟨R, fun n hn H s₀ hs r hr => ?_⟩
  exact hf (⟨⟨n, hn⟩, H⟩, ⟨s₀, hs⟩) r ((hR ⟨_, rfl⟩).trans hr)

/-- A long list of numbers at most `D` contains one of them often. -/
theorem exists_often_of (L : Multiset ℕ) (D : ℕ) (h : ∀ i ∈ L, i ≤ D) (R : ℕ)
    (hL : (D + 1) * R * D < L.sum) : ∃ i < D + 1, R ≤ L.count i ∧ i ∈ L := by
  by_contra hcon
  push Not at hcon
  have h1 : L.sum ≤ L.card * D := Multiset.sum_le_card_nsmul L D h
  have h2 : L.card = ∑ i ∈ range (D + 1), L.count i :=
    (Multiset.sum_count_eq_card fun i hi => mem_range.2 (Nat.lt_succ_iff.2 (h i hi))).symm
  have h3 : ∑ i ∈ range (D + 1), L.count i ≤ ∑ _i ∈ range (D + 1), R := by
    refine sum_le_sum fun i hi => ?_
    by_cases hiL : i ∈ L
    · by_contra hlt
      exact hcon i (mem_range.1 hi) (by omega) hiL
    · rw [Multiset.count_eq_zero.2 hiL]; exact Nat.zero_le _
  rw [sum_const, card_range, smul_eq_mul, ← h2] at h3
  have := Nat.mul_le_mul_right D h3
  omega

/-- From large noncomplete parts to large orders. -/
theorem fixed_size_of_noncomplete (Δ M : ℕ)
    (big : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Divisible G → (∀ v, G.degree v ≤ Δ) →
      M ≤ noncompletePart G → ∀ k,
      numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Divisible G →
    (∀ v, G.degree v ≤ Δ) → N ≤ Fintype.card V → ∀ k,
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  obtain ⟨R, hR⟩ := uniform_threshold_of M (Δ + 2)
  refine ⟨M + (Δ + 2) * R * (Δ + 1) + 1, fun V _ G h hD hN k => ?_⟩
  by_cases hbig : M ≤ noncompletePart G
  · exact big V G h hD hbig k
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.split
  refine Good.final ?_ k
  have hL : ∀ i ∈ L, i ≤ Δ + 1 := by
    intro i hi
    obtain ⟨_, v, hv⟩ := h3 i hi
    rw [← hv, cd_degree]; exact Nat.succ_le_succ (hD v)
  obtain ⟨i, hi, hc, hiL⟩ := exists_often_of L (Δ + 1) hL R (by
    rw [show Δ + 1 + 1 = Δ + 2 from rfl]; omega)
  let f : H ≃g H.map (Fintype.equivFin W).toEmbedding := SimpleGraph.Iso.map (Fintype.equivFin W) H
  have g := hR (Fintype.card W) (by omega) (H.map (Fintype.equivFin W).toEmbedding) i hi
    (L.count i) hc (noComplete_iso f h1) (fun j => by rw [← degCount_iso f]; exact h2 j)
    (h3 i hiL).1
  have eb : benchR (Fintype.card (Fin (Fintype.card W)) + 1)
      (degCount (H.map (Fintype.equivFin W).toEmbedding)) =
      benchR (Fintype.card W + 1) (degCount H) := by
    rw [Fintype.card_fin, funext (degCount_iso f)]
  rw [← genA_iso f, eb] at g
  have sp : (L.map fun i : ℕ => lin (i : ℝ)).prod =
      ((L.filter fun j => j ≠ i).map fun i : ℕ => lin (i : ℝ)).prod * lin (i : ℝ) ^ L.count i := by
    conv_lhs => rw [← Multiset.filter_add_not (fun j => j ≠ i) L]
    rw [Multiset.map_add, Multiset.prod_add]
    congr 1
    have : L.filter (fun j => ¬ j ≠ i) = Multiset.replicate (L.count i) i := by
      simp only [not_not]; exact Multiset.filter_eq' L i
    rw [this, Multiset.map_replicate, Multiset.prod_replicate]
  rw [h7, h8, sp, mul_assoc, mul_assoc]
  exact g.multiset _

end FixedSize
