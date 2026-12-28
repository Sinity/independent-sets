import FixedNine.CertA
import FixedNine.CertB
import FixedNine.CertC
import FixedNine.CertD
import FixedNine.Histories
import FixedNine.Total

/-!
# Maximum degree nine, explicit ranges

Without complete components the comparison holds at every rank from 100. Hence it holds at every rank
as soon as the components that are not complete have at least 2136 vertices together. If all complete
components have order `a`, then `ordr a` vertices suffice. Hence the comparison holds at every rank for
all orders from 54189.

Low ranks come from signed histories. At the other ranks the ratios lie in a window `[L, U]`: above `U`
the low ranks take over, and a set of `k + 1` vertices excludes at most `10 (k + 1)` vertices.
-/

open Finset DaviesKangOccupancy Polynomial
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A bound for the average of the test function implies the comparison at one rank. -/
theorem Matches.of_mean {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s) {k : ℕ} (hk0 : 0 < k)
    (F1 : ∑ I ∈ ind G k, ∑ v, fr G (ratio G k I) v ≤ indCount G k * k) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  by_cases hm : k < Fintype.card ι
  swap
  · have z : bk s (k + 1) = 0 := esym_eq_zero (by rw [card_univ]; omega)
    rw [z, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (h.bk_nonneg k)
  rcases Nat.eq_zero_or_pos (indCount G k) with h0 | ha
  · rw [h0, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (h.bk_nonneg k)
  have ha' : (0 : ℝ) < indCount G k := Nat.cast_pos.2 ha
  have hb := h.bk_pos hm.le
  set c : Finset V → ℝ := ratio G k with hc
  set c0 := (∑ I ∈ ind G k, c I) / indCount G k with hc0
  have F2 : ∑ v, fr G c0 v ≤ k := by
    have : indCount G k * ∑ v, fr G c0 v ≤ indCount G k * k := by
      refine le_trans ?_ F1
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun v _ => mean_recip (ind G k) (card_pos.1 ha) c
        (fun I _ => ratio_nonneg k I) (Nat.cast_pos.2 (cd_pos v))
    exact le_of_mul_le_mul_left this ha'
  have hc00 : 0 ≤ c0 := div_nonneg (sum_nonneg fun I _ => ratio_nonneg k I) ha'.le
  set d := (k + 1) * bk s (k + 1) / (k * bk s k) with hd
  have hd0 : 0 ≤ d := div_nonneg (mul_nonneg (by positivity) (h.bk_nonneg _)) (by positivity)
  have F3 : (k : ℝ) ≤ ∑ v, fr G d v := by
    have := bench_point (fun j => (s j : ℝ)) univ (fun j _ => Nat.cast_pos.2 (h.pos j)) hk0
      (by rwa [card_univ]) hd0 (by
        change d * k * bk s k = (k + 1) * bk s (k + 1)
        rw [hd]; field_simp)
    refine this.trans (le_of_eq ?_)
    have := h.sum_eq (fun x => 1 / (d + x))
    unfold fr
    rw [this]
    exact sum_congr rfl fun j _ => by rw [mul_one_div]
  have F4 : d ≤ c0 := by
    by_contra hlt
    push Not at hlt
    have hne : (univ : Finset V).Nonempty := by
      obtain ⟨I, hI⟩ := card_pos.1 ha
      have : 0 < I.card := by rw [(mem_ind.1 hI).2]; omega
      obtain ⟨v, _⟩ := card_pos.1 this
      exact ⟨v, mem_univ v⟩
    have : ∑ v, fr G d v < ∑ v, fr G c0 v := sum_lt_sum_of_nonempty hne fun v _ => by
      have p : (0 : ℝ) < cd G v := Nat.cast_pos.2 (cd_pos v)
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  have F5 : ∑ I ∈ ind G k, c I = (k + 1) * indCount G (k + 1) / k := by
    rw [← avail_sum, sum_div]; rfl
  rw [hc0, F5, hd, div_div, div_le_div_iff₀ (by positivity) (by positivity)] at F4
  have p : (0 : ℝ) < (k + 1) * k := by positivity
  refine le_of_mul_le_mul_left ?_ p
  linarith

/-- Low ranks with one check for the largest. -/
theorem Matches.low_from {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hD : ∀ v, cd G v ≤ 10) {K N : ℕ} (h1 : 20 * K + 20 ≤ N)
    (h2 : 10 * (N - (20 * K + 10)) + 200 * K ≤ (N - (20 * K + 10)) ^ 2) (hN : N ≤ Fintype.card V)
    {k : ℕ} (hk : k ≤ K) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 20 * K + 10 ≤ N)
  rw [Nat.add_sub_cancel_left] at h2
  have a1 : (10 : ℝ) ≤ M := by exact_mod_cast (by omega : 10 ≤ M)
  have a2 : 10 * (M : ℝ) + 200 * K ≤ (M : ℝ) ^ 2 := by exact_mod_cast h2
  have a3 : 20 * (K : ℝ) + 10 + M ≤ Fintype.card V := by exact_mod_cast hN
  have a4 : (k : ℝ) ≤ K := by exact_mod_cast hk
  refine Cone.low_rank_two h (D := 10) (by norm_num) hD ?_ ?_
  · push_cast; linarith
  · push_cast
    set n : ℝ := (Fintype.card V : ℝ)
    have b1 : (M : ℝ) / 10 ≤ n / 10 - 2 * k - 1 := by linarith
    set m := n / 10 - 2 * k - 1 with hm
    have b2 : 0 ≤ (m - M / 10) * (m + M / 10 - 1) := mul_nonneg (by linarith) (by linarith)
    have : n / 10 - 1 = m + 2 * k := by rw [hm]; ring
    rw [this]
    linarith

/-- Upper end of the window. -/
theorem Matches.upper {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hD : ∀ v, cd G v ≤ 10) {k₀ k : ℕ} (hk : k₀ ≤ k) {U : ℝ} (hU : 19 ≤ U)
    (h1 : 28 * (U - 19) + 200 ≤ (U - 19) ^ 2 * k₀) (h2 : 19 ≤ (U - 19) * k₀) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k ∨
      ∀ K ∈ ind G (k + 1), ratio G k K ≤ U := by
  have kk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  set δ := U - 19 with hδ
  have d0 : 0 ≤ δ := by linarith
  have h1' : 28 * δ + 200 ≤ δ ^ 2 * k := h1.trans (mul_le_mul_of_nonneg_left kk (by positivity))
  have h2' : 19 ≤ δ * k := h2.trans (mul_le_mul_of_nonneg_left kk d0)
  have k0 : (0 : ℝ) < k := by
    rcases (Nat.cast_nonneg k : (0 : ℝ) ≤ k).eq_or_lt with h | h
    · rw [← h, mul_zero] at h2'; linarith
    · exact h
  by_cases hn : (Fintype.card V : ℝ) ≤ U * k + (k + 1)
  · right
    intro K hK
    unfold ratio
    rw [div_le_iff₀ k0]
    have dis : Disjoint (FreeVolume.avail G K) K := disjoint_left.2 fun y hy hyK => by
      rw [mem_avail, disjoint_left] at hy
      exact hy hyK (self_mem_nb G y)
    have := card_le_univ (FreeVolume.avail G K ∪ K)
    rw [card_union_of_disjoint dis, (mem_ind.1 hK).2] at this
    have : ((FreeVolume.avail G K).card : ℝ) + (k + 1) ≤ Fintype.card V := by exact_mod_cast this
    linarith
  · left
    push Not at hn
    refine Cone.low_rank_two h (D := 10) (by norm_num) hD ?_ ?_
    · push_cast
      have : U = δ + 19 := by rw [hδ]; ring
      rw [this] at hn; linarith
    · push_cast
      set n : ℝ := (Fintype.card V : ℝ)
      have : U = δ + 19 := by rw [hδ]; ring
      rw [this] at hn
      set m := n / 10 - 2 * k - 1 with hm
      have b1 : (δ * k - 9) / 10 ≤ m := by rw [hm]; linarith
      have b2 : 0 ≤ (m - (δ * k - 9) / 10) * (m + (δ * k - 9) / 10 - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have b3 := mul_le_mul_of_nonneg_right h1' k0.le
      have : n / 10 - 1 = m + 2 * k := by rw [hm]; ring
      rw [this]
      linarith

/-- Lower end of the window. -/
theorem ratio_lower (hD : ∀ v, cd G v ≤ 10) {k : ℕ} (hk : 0 < k) {L : ℝ}
    (hL : (L + 10) * k + 10 ≤ Fintype.card V) {K : Finset V} (hK : K ∈ ind G (k + 1)) :
    L ≤ ratio G k K := by
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold ratio
  rw [le_div_iff₀ k0]
  have cover : (univ : Finset V) ⊆ FreeVolume.avail G K ∪ K.biUnion (nb G) := by
    intro y _
    by_cases hy : y ∈ FreeVolume.avail G K
    · exact mem_union_left _ hy
    · rw [mem_avail, disjoint_left] at hy
      push Not at hy
      obtain ⟨b, hb, h⟩ := hy
      exact mem_union_right _ (mem_biUnion.2 ⟨b, hb, mem_nb_comm.1 h⟩)
  have c1 := (card_le_card cover).trans (card_union_le _ _)
  have c2 : (K.biUnion (nb G)).card ≤ (k + 1) * 10 := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul K _ 10 fun b _ => hD b).trans ?_)
    rw [(mem_ind.1 hK).2, smul_eq_mul]
  rw [card_univ] at c1
  have : (Fintype.card V : ℝ) ≤ (FreeVolume.avail G K).card + (k + 1) * 10 := by
    exact_mod_cast c1.trans (Nat.add_le_add_left c2 _)
  linarith

/-- One certificate covers the ranks for which the ratios stay in its window. -/
theorem Matches.stage {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s) {a : ℕ} (ha : a ≤ 10)
    (hp : Nine.Pad G a) (hD : ∀ v, cd G v ≤ 10) {k₀ n k : ℕ} {L U : ℚ}
    (c : Nine.cert a k₀ L U n = true) (hk₀ : 100 ≤ k₀) (hL : 0 ≤ L) (hLU : L ≤ U) (hU : 19 ≤ U)
    (h1 : 28 * (U - 19) + 200 ≤ (U - 19) ^ 2 * k₀) (h2 : 19 ≤ (U - 19) * k₀) (hk : k₀ ≤ k)
    (hl : L = 0 ∨ ((L : ℝ) + 10) * k + 10 ≤ Fintype.card V) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  rcases h.upper hD hk (U := (U : ℝ)) (by exact_mod_cast hU) (by exact_mod_cast h1)
    (by exact_mod_cast h2) with e | e
  · exact e
  refine h.of_mean (by omega) (Nine.mean_bound hD ha hp (Nine.cert_fine ha hk₀ hL hLU c) hk₀ hk
    fun K hK => ⟨?_, e K hK⟩)
  rcases hl with rfl | hl
  · rw [Rat.cast_zero]; exact ratio_nonneg k K
  · exact ratio_lower hD (by omega) hl hK

/-- **Every rank from 100**, without complete components. -/
theorem Matches.rank_free {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 0) (hD : ∀ v, cd G v ≤ 10) {k : ℕ} (hk : 100 ≤ k) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k :=
  h.stage (by norm_num) hp hD Nine.cert_0_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hk (Or.inl rfl)

/-- Orders that suffice when all complete components have order `a`. -/
def ordr : ℕ → ℕ
  | 0 => 2136 | 1 => 11175 | 2 => 6465 | 3 => 4625 | 4 => 3209 | 5 => 2219
  | 6 => 2921 | 7 => 3969 | 8 => 5198 | 9 => 6505 | _ => 7912

theorem Matches.pad_1 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 1) (hD : ∀ v, cd G v ≤ 10) (hN : 11175 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  have hN' : (11175 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  by_cases k0 : k ≤ 541
  · exact h.low_from hD (K := 541) (N := 11175) (by norm_num) (by norm_num) hN k0
  by_cases k1 : k ≤ 873
  · have hk : (k : ℝ) ≤ 873 := by exact_mod_cast k1
    exact h.stage (by norm_num) hp hD Nine.cert_1_0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  by_cases k2 : k ≤ 1055
  · have hk : (k : ℝ) ≤ 1055 := by exact_mod_cast k2
    exact h.stage (by norm_num) hp hD Nine.cert_1_1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  by_cases k3 : k ≤ 1086
  · have hk : (k : ℝ) ≤ 1086 := by exact_mod_cast k3
    exact h.stage (by norm_num) hp hD Nine.cert_1_2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  by_cases k4 : k ≤ 1093
  · have hk : (k : ℝ) ≤ 1093 := by exact_mod_cast k4
    exact h.stage (by norm_num) hp hD Nine.cert_1_3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  exact h.stage (by norm_num) hp hD Nine.cert_1_4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_2 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 2) (hD : ∀ v, cd G v ≤ 10) (hN : 6465 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  by_cases k0 : k ≤ 310
  · exact h.low_from hD (K := 310) (N := 6465) (by norm_num) (by norm_num) hN k0
  exact h.stage (by norm_num) hp hD Nine.cert_2_0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_3 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 3) (hD : ∀ v, cd G v ≤ 10) (hN : 4625 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  by_cases k0 : k ≤ 220
  · exact h.low_from hD (K := 220) (N := 4625) (by norm_num) (by norm_num) hN k0
  exact h.stage (by norm_num) hp hD Nine.cert_3_0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_4 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 4) (hD : ∀ v, cd G v ≤ 10) (hN : 3209 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  by_cases k0 : k ≤ 151
  · exact h.low_from hD (K := 151) (N := 3209) (by norm_num) (by norm_num) hN k0
  exact h.stage (by norm_num) hp hD Nine.cert_4_0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_5 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 5) (hD : ∀ v, cd G v ≤ 10) (hN : 2219 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  have hN' : (2219 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  by_cases k0 : k ≤ 103
  · exact h.low_from hD (K := 103) (N := 2219) (by norm_num) (by norm_num) hN k0
  by_cases k1 : k ≤ 137
  · have hk : (k : ℝ) ≤ 137 := by exact_mod_cast k1
    exact h.stage (by norm_num) hp hD Nine.cert_5_0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  by_cases k2 : k ≤ 209
  · have hk : (k : ℝ) ≤ 209 := by exact_mod_cast k2
    exact h.stage (by norm_num) hp hD Nine.cert_5_1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  exact h.stage (by norm_num) hp hD Nine.cert_5_2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_6 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 6) (hD : ∀ v, cd G v ≤ 10) (hN : 2921 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  have hN' : (2921 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  by_cases k0 : k ≤ 137
  · exact h.low_from hD (K := 137) (N := 2921) (by norm_num) (by norm_num) hN k0
  by_cases k1 : k ≤ 141
  · have hk : (k : ℝ) ≤ 141 := by exact_mod_cast k1
    exact h.stage (by norm_num) hp hD Nine.cert_6_0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  by_cases k2 : k ≤ 167
  · have hk : (k : ℝ) ≤ 167 := by exact_mod_cast k2
    exact h.stage (by norm_num) hp hD Nine.cert_6_1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  by_cases k3 : k ≤ 223
  · have hk : (k : ℝ) ≤ 223 := by exact_mod_cast k3
    exact h.stage (by norm_num) hp hD Nine.cert_6_2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  exact h.stage (by norm_num) hp hD Nine.cert_6_3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_7 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 7) (hD : ∀ v, cd G v ≤ 10) (hN : 3969 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  have hN' : (3969 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  by_cases k0 : k ≤ 188
  · exact h.low_from hD (K := 188) (N := 3969) (by norm_num) (by norm_num) hN k0
  by_cases k1 : k ≤ 226
  · have hk : (k : ℝ) ≤ 226 := by exact_mod_cast k1
    exact h.stage (by norm_num) hp hD Nine.cert_7_0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  by_cases k2 : k ≤ 375
  · have hk : (k : ℝ) ≤ 375 := by exact_mod_cast k2
    exact h.stage (by norm_num) hp hD Nine.cert_7_1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  exact h.stage (by norm_num) hp hD Nine.cert_7_2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_8 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 8) (hD : ∀ v, cd G v ≤ 10) (hN : 5198 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  have hN' : (5198 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  by_cases k0 : k ≤ 248
  · exact h.low_from hD (K := 248) (N := 5198) (by norm_num) (by norm_num) hN k0
  by_cases k1 : k ≤ 334
  · have hk : (k : ℝ) ≤ 334 := by exact_mod_cast k1
    exact h.stage (by norm_num) hp hD Nine.cert_8_0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  exact h.stage (by norm_num) hp hD Nine.cert_8_1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_9 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 9) (hD : ∀ v, cd G v ≤ 10) (hN : 6505 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  have hN' : (6505 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  by_cases k0 : k ≤ 312
  · exact h.low_from hD (K := 312) (N := 6505) (by norm_num) (by norm_num) hN k0
  by_cases k1 : k ≤ 615
  · have hk : (k : ℝ) ≤ 615 := by exact_mod_cast k1
    exact h.stage (by norm_num) hp hD Nine.cert_9_0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inr (by push_cast; linarith))
  exact h.stage (by norm_num) hp hD Nine.cert_9_1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_10 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 10) (hD : ∀ v, cd G v ≤ 10) (hN : 7912 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  by_cases k0 : k ≤ 381
  · exact h.low_from hD (K := 381) (N := 7912) (by norm_num) (by norm_num) hN k0
  exact h.stage (by norm_num) hp hD Nine.cert_10_0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (Or.inl rfl)

theorem Matches.pad_0 {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (hp : Nine.Pad G 0) (hD : ∀ v, cd G v ≤ 10) (hN : 2136 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  by_cases k0 : k ≤ 99
  · exact h.low_from hD (K := 99) (N := 2136) (by norm_num) (by norm_num) hN k0
  · exact h.rank_free hp hD (by omega)

theorem Matches.all_pad {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s) {a : ℕ} (ha : a ≤ 10)
    (hp : Nine.Pad G a) (hD : ∀ v, cd G v ≤ 10) (hN : ordr a ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  interval_cases a
  exacts [h.pad_0 hp hD hN k, h.pad_1 hp hD hN k, h.pad_2 hp hD hN k, h.pad_3 hp hD hN k,
    h.pad_4 hp hD hN k, h.pad_5 hp hD hN k, h.pad_6 hp hD hN k, h.pad_7 hp hD hN k,
    h.pad_8 hp hD hN k, h.pad_9 hp hD hN k, h.pad_10 hp hD hN k]

/-- **Low ranks for every maximum degree.** Let `G` be divisible with maximum degree at most `Δ` and put
`W = n / (Δ + 1)`. The comparison holds at rank `k` if `2 k + 2 ≤ W` and `W - 1 ≤ (W - 2 k - 1) ^ 2`.
Complete components are allowed. -/
theorem fixed_size_of_low_rank (h : Divisible G) {Δ k : ℕ} (hD : ∀ v, G.degree v ≤ Δ)
    (h1 : 2 * (k : ℝ) + 2 ≤ (Fintype.card V : ℝ) / (Δ + 1))
    (h2 : (Fintype.card V : ℝ) / (Δ + 1) - 1 ≤
      ((Fintype.card V : ℝ) / (Δ + 1) - 2 * k - 1) ^ 2) :
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  obtain ⟨ι, _, s, hs, e⟩ := h.matches
  have := Cone.low_rank_two hs (D := Δ + 1) (k := k) (Nat.succ_pos Δ)
    (fun v => by rw [cd_degree]; exact Nat.succ_le_succ (hD v)) (by exact_mod_cast h1)
    (by exact_mod_cast h2)
  rw [← genB_coeff, ← genB_coeff, e, ← benchmark_coeff, ← benchmark_coeff] at this
  rw [numIndep_eq, numIndep_eq]
  exact_mod_cast this

/-- **Every rank from 100.** Let `G` be divisible with maximum degree at most nine, and let no
component be complete. Then the comparison holds for every `k ≥ 100`, whatever the order. -/
theorem fixed_size_nine_of_rank (h : Divisible G) (hD : ∀ v, G.degree v ≤ 9)
    (hc : ∀ v, ¬ G.IsClique (G.connectedComponentMk v).supp) {k : ℕ} (hk : 100 ≤ k) :
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  obtain ⟨ι, _, s, hs, e⟩ := h.matches
  have nc : NoComplete G := fun v => (onPath_iff v).2 (hc v)
  have := hs.rank_free (fun v hv => absurd (nc v) hv)
    (fun v => by rw [cd_degree]; exact Nat.succ_le_succ (hD v)) hk
  rw [← genB_coeff, ← genB_coeff, e, ← benchmark_coeff, ← benchmark_coeff] at this
  rw [numIndep_eq, numIndep_eq]
  exact_mod_cast this

/-- **Every rank from order 2136.** Let `G` be divisible with maximum degree at most nine, and let its
components that are not complete have at least 2136 vertices together. Then the comparison holds for
every size. -/
theorem fixed_size_nine_of_noncomplete (h : Divisible G) (hD : ∀ v, G.degree v ≤ 9)
    (hN : 2136 ≤ noncompletePart G) (k : ℕ) :
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.split
  refine Good.final ?_ k
  rw [h7, h8]
  obtain ⟨ι, _, s, hs, e⟩ := h2.matches
  rw [← e]
  refine Good.multiset ⟨fun k => ?_, genA_nn, genB_nn s, hs.genB_init⟩ L
  rw [genA_coeff, genA_coeff, genB_coeff, genB_coeff]
  refine hs.all_pad (a := 0) (by norm_num) (fun v hv => absurd (h1 v) hv) (fun w => ?_)
    (by rw [h6]; exact hN) k
  obtain ⟨v, _, hv⟩ := h4 w
  rw [← hv, cd_degree]
  exact Nat.succ_le_succ (hD v)

/-- **Main theorem.** Let `G` be divisible with maximum degree at most nine and at least 54189
vertices. Then the comparison holds for every size. -/
theorem fixed_size_nine (h : Divisible G) (hD : ∀ v, G.degree v ≤ 9)
    (hN : 54189 ≤ Fintype.card V) (k : ℕ) :
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k :=
  fixed_size_of_pads 9 ordr
    (fun _ _ ha _ _ _ _ _ _ hs hp hD' hW k => hs.all_pad ha hp hD' hW k) h hD
    (lt_of_lt_of_le (by decide) hN) k

end FixedSize
