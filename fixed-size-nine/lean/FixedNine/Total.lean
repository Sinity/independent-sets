import FixedNine.Rank
import FixedSize.Main

/-!
# Graphs whose complete components have one order

`peel_but` splits off all complete components except those of order `a`. If the comparison holds for
the remaining graph as soon as it has `T a` vertices, for each `a`, then it holds for all graphs with
at least `∑ T a` vertices.
-/

open Finset DaviesKangOccupancy Polynomial
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

open Nine (Pad)

/-- Split off all complete components whose order is not `a`. -/
theorem peel_but (a : ℕ) (n : ℕ) : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (L : Multiset ℕ), Pad H a ∧
      (∀ i ∈ L, 0 < i ∧ ∃ v, cd G v = i) ∧ (∀ w, ∃ v, cd G v = cd H w) ∧
      Fintype.card V = Fintype.card W + L.sum ∧
      Fintype.card W = (univ.filter fun v => OnPath G v ∨ cd G v = a).card ∧
      (∀ i, (univ.filter fun v => cd G v = i).card =
        (univ.filter fun w => cd H w = i).card + i * L.count i) ∧
      genA G = (L.map fun i : ℕ => lin (i : ℝ)).prod * genA H := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ G hn
  by_cases hc : Pad G a
  · refine ⟨V, inferInstance, G, 0, hc, by simp, fun w => ⟨w, rfl⟩, by simp, ?_, by simp, by simp⟩
    rw [filter_true_of_mem fun v _ => or_iff_not_imp_left.2 (hc v), card_univ]
  unfold Nine.Pad at hc
  push Not at hc
  obtain ⟨v, hv, hva⟩ := hc
  have sp := card_split (G := G) hv (fun _ => True)
  simp only [filter_true, card_univ] at sp
  have cp : (nb G v).card = cd G v := rfl
  have hpos := cd_pos (G := G) v
  have same : ∀ b ∈ nb G v, cd G b = cd G v := fun b hb => by rw [cd, cd, nb_const hv hb]
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7⟩ :=
    ih (Fintype.card (Out G v)) (by omega) (Out G v) (outG G v) rfl
  refine ⟨W, iW, H, cd G v ::ₘ L, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Multiset.mem_cons.1 hi with rfl | hi
    · exact ⟨hpos, v, rfl⟩
    · obtain ⟨p, w, hw⟩ := h2 i hi
      exact ⟨p, w.1, by rw [← out_cd hv, hw]⟩
  · intro w
    obtain ⟨b, hb⟩ := h3 w
    exact ⟨b.1, by rw [← out_cd hv, hb]⟩
  · rw [Multiset.sum_cons]; omega
  · have e0 : (nb G v).filter (fun v => OnPath G v ∨ cd G v = a) = ∅ := filter_false_of_mem
      fun b hb h => h.elim (not_onPath_of_mem hv hb) fun e => hva ((same b hb).symm.trans e)
    rw [h5, card_split hv (fun v => OnPath G v ∨ cd G v = a), e0, card_empty, add_zero]
    congr 1
    ext w; simp [out_onPath hv, out_cd hv]
  · intro i
    rw [card_split hv (fun b => cd G b = i)]
    have e1 : (univ.filter fun w : Out G v => cd G w.1 = i) =
        univ.filter fun w => cd (outG G v) w = i := by ext w; simp [out_cd hv]
    have e2 : ((nb G v).filter fun b => cd G b = i).card = if cd G v = i then i else 0 := by
      split_ifs with h
      · rw [filter_true_of_mem fun b hb => (same b hb).trans h, cp, h]
      · rw [filter_false_of_mem fun b hb e => h ((same b hb).symm.trans e), card_empty]
    rw [e1, h6, e2, Multiset.count_cons]
    by_cases h : i = cd G v
    · rw [ite_eq_left h.symm, ite_eq_left h]; ring
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; ring
  · rw [genA_step hv, h7, Multiset.map_cons, Multiset.prod_cons, mul_assoc]

/-- The remaining graph is divisible and the benchmark splits. -/
theorem Divisible.split_but (h : Divisible G) (a : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (L : Multiset ℕ), Pad H a ∧ Divisible H ∧
      (∀ w, ∃ v, cd G v = cd H w) ∧
      Fintype.card W = (univ.filter fun v => OnPath G v ∨ cd G v = a).card ∧
      genA G = (L.map fun i : ℕ => lin (i : ℝ)).prod * genA H ∧
      benchR (Fintype.card V + 1) (degCount G) =
        (L.map fun i : ℕ => lin (i : ℝ)).prod * benchR (Fintype.card W + 1) (degCount H) := by
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7⟩ := peel_but a _ V G rfl
  have hc (i : ℕ) : degCount G i = degCount H i + i * L.count i := by
    rw [degCount_eq, degCount_eq]; exact h6 i
  refine ⟨W, iW, H, L, h1, fun i => ?_, h3, h5, h7, ?_⟩
  · have := h i
    rw [hc] at this
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).1 this
  · rw [← benchR_extend (N := Fintype.card W + 1) (M := Fintype.card V + 1) (by omega)
      (fun i hi => degCount_zero (by omega))]
    rw [prod_multiset_map_count]
    have hsub : L.toFinset ⊆ range (Fintype.card V + 1) := by
      intro i hi
      obtain ⟨_, v, hv⟩ := h2 i (Multiset.mem_toFinset.1 hi)
      have : cd G v ≤ Fintype.card V := card_le_univ _
      exact mem_range.2 (by omega)
    rw [prod_subset hsub fun i _ hi => by
      rw [Multiset.count_eq_zero.2 fun h => hi (Multiset.mem_toFinset.2 h), pow_zero]]
    rw [benchR, benchR, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_add, hc]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : L.count 0 = 0 := Multiset.count_eq_zero.2 fun h => lt_irrefl _ (h2 0 h).1
      simp [this]
    · rw [Nat.add_mul_div_left _ _ hi, Nat.add_comm]

/-- **One order suffices.** If the comparison holds for graphs whose complete components have order
`a` and which have at least `T a` vertices, then it holds for all graphs on more than
`∑ (T a - 1)` vertices. -/
theorem fixed_size_of_pads (Δ : ℕ) (T : ℕ → ℕ)
    (big : ∀ a, 1 ≤ a → a ≤ Δ + 1 → ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) {ι : Type}
      [Fintype ι] {s : ι → ℕ}, Matches H s → Pad H a → (∀ w, cd H w ≤ Δ + 1) →
      T a ≤ Fintype.card W → ∀ k, (indCount H k : ℝ) * bk s (k + 1) ≤ indCount H (k + 1) * bk s k)
    (h : Divisible G) (hD : ∀ v, G.degree v ≤ Δ)
    (hN : ∑ i ∈ range (Δ + 1), (T (i + 1) - 1) < Fintype.card V) (k : ℕ) :
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  have hD' : ∀ v, cd G v ≤ Δ + 1 := fun v => by rw [cd_degree]; exact Nat.succ_le_succ (hD v)
  obtain ⟨i, hi, hT⟩ : ∃ i ∈ range (Δ + 1),
      T (i + 1) ≤ (univ.filter fun v => OnPath G v ∨ cd G v = i + 1).card := by
    by_contra hcon
    push Not at hcon
    have cover : (univ : Finset V) ⊆ (range (Δ + 1)).biUnion fun i =>
        univ.filter fun v => OnPath G v ∨ cd G v = i + 1 := by
      intro v _
      have h1 := cd_pos (G := G) v
      have h2 := hD' v
      exact mem_biUnion.2 ⟨cd G v - 1, mem_range.2 (by omega),
        mem_filter.2 ⟨mem_univ _, Or.inr (by omega)⟩⟩
    have c1 := (card_le_card cover).trans card_biUnion_le
    have c2 : ∑ i ∈ range (Δ + 1), (univ.filter fun v => OnPath G v ∨ cd G v = i + 1).card ≤
        ∑ i ∈ range (Δ + 1), (T (i + 1) - 1) := sum_le_sum fun i hi => by have := hcon i hi; omega
    rw [card_univ] at c1
    omega
  obtain ⟨W, iW, H, L, h1, h2, h3, h5, h7, h8⟩ := h.split_but (i + 1)
  refine Good.final ?_ k
  rw [h7, h8]
  obtain ⟨ι, _, s, hs, e⟩ := h2.matches
  rw [← e]
  refine Good.multiset ⟨fun k => ?_, genA_nn, genB_nn s, hs.genB_init⟩ L
  rw [genA_coeff, genA_coeff, genB_coeff, genB_coeff]
  refine big (i + 1) (by omega) (by have := mem_range.1 hi; omega) W H hs h1 (fun w => ?_)
    (by rw [h5]; exact hT) k
  obtain ⟨v, hv⟩ := h3 w
  rw [← hv]; exact hD' v

end FixedSize
