import FixedSize.Padding
import FixedSize.Reduce
import IndependentSets.Ray
import Mathlib.Tactic.LinearCombination

/-!
# Graphs without complete components after padding
-/

open Finset DaviesKangOccupancy Polynomial
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The generating polynomial of the numbers of independent sets. -/
def genA : ℝ[X] := ∑ k ∈ range (Fintype.card V + 1), C (indCount G k : ℝ) * X ^ k

variable {G}

theorem indCount_eq_zero {k : ℕ} (hk : Fintype.card V < k) : indCount G k = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun I hI => ?_)
  have := card_le_univ I
  have := (mem_ind.1 hI).2
  omega

theorem genA_coeff (k : ℕ) : (genA G).coeff k = indCount G k := by
  simp only [genA, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq (range _) k]
  split_ifs with h
  · rfl
  · rw [indCount_eq_zero (by simpa using h), Nat.cast_zero]

/-- The polynomial of a disjoint union of complete graphs. -/
def genB {ι : Type*} [Fintype ι] (s : ι → ℕ) : ℝ[X] := ∏ j, lin (s j)

theorem lin_prod_coeff {ι : Type*} (s : ι → ℝ) (T : Finset ι) (k : ℕ) :
    (∏ j ∈ T, lin (s j)).coeff k = esym s T k := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp
    · rw [prod_empty, esym_empty_succ, coeff_one, ite_eq_right (by omega)]
  | insert a T ha ih =>
    rw [prod_insert ha]
    rcases k with _ | k
    · rw [lin_coeff_zero, ih]; simp
    · rw [lin_coeff_succ, ih, ih, esym_insert s ha]

theorem genB_coeff {ι : Type*} [Fintype ι] (s : ι → ℕ) (k : ℕ) : (genB s).coeff k = bk s k :=
  lin_prod_coeff _ _ _

/-- Evaluation of the benchmark and of its derivative. -/
theorem esym_eval {ι : Type*} (s : ι → ℝ) {t : ℝ} (T : Finset ι) (h : ∀ i ∈ T, 0 < 1 + s i * t)
    (N : ℕ) (hN : T.card ≤ N) :
    ∑ k ∈ range (N + 1), esym s T k * t ^ k = ∏ i ∈ T, (1 + s i * t) ∧
    ∑ k ∈ range (N + 1), (k : ℝ) * (esym s T k * t ^ k) =
      (∏ i ∈ T, (1 + s i * t)) * ∑ i ∈ T, s i * t / (1 + s i * t) := by
  induction T using Finset.induction_on generalizing N with
  | empty => constructor <;> rw [sum_range_succ'] <;> simp [esym_empty_succ]
  | insert a T ha ih =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by rw [card_insert_of_notMem ha] at hN; omega⟩
    have hM : T.card ≤ M := by rw [card_insert_of_notMem ha] at hN; omega
    have h' : ∀ i ∈ T, 0 < 1 + s i * t := fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨a1, a2⟩ := ih h' (M + 1) (by omega)
    obtain ⟨b1, b2⟩ := ih h' M hM
    have pa := h a (mem_insert_self a T)
    rw [sum_range_succ'] at a1 a2
    simp only [esym_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at a1 a2
    rw [sum_range_succ' _ (M + 1), sum_range_succ' _ (M + 1), prod_insert ha, sum_insert ha]
    simp only [esym_insert s ha, esym_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero]
    have e1 : ∑ k ∈ range (M + 1), (esym s T (k + 1) + s a * esym s T k) * t ^ (k + 1) =
        ∑ k ∈ range (M + 1), esym s T (k + 1) * t ^ (k + 1) +
          s a * t * ∑ k ∈ range (M + 1), esym s T k * t ^ k := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    have e2 : ∑ k ∈ range (M + 1), ((k + 1 : ℕ) : ℝ) *
          ((esym s T (k + 1) + s a * esym s T k) * t ^ (k + 1)) =
        ∑ k ∈ range (M + 1), ((k + 1 : ℕ) : ℝ) * (esym s T (k + 1) * t ^ (k + 1)) +
          s a * t * (∑ k ∈ range (M + 1), (k : ℝ) * (esym s T k * t ^ k) +
            ∑ k ∈ range (M + 1), esym s T k * t ^ k) := by
      rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by push_cast; ring
    rw [e1, e2, a2, b1, b2]
    refine ⟨by linarith, ?_⟩
    generalize ∏ i ∈ T, (1 + s i * t) = P
    generalize ∑ i ∈ T, s i * t / (1 + s i * t) = Q
    have : (1 + s a * t) * (s a * t / (1 + s a * t)) = s a * t := by field_simp
    linear_combination -P * this

theorem indCount_zero : indCount G 0 = 1 := by
  have : (indCount G 0 : ℝ) = 1 := by rw [← coeff_ind, FreeVolume.coeff_zero]
  exact_mod_cast this

section matched

variable {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
include h

omit h in
theorem signed_one (f : V → ℝ) :
    S G (fun _ => 1) (fun I => I.card = 1) (FreeVolume.signed G (fun _ => 1) f) = 0 := by
  rw [S_ind]
  refine sum_eq_zero fun I hI => sum_eq_zero fun u _ => ?_
  have : (FreeVolume.hits G I u).card ≤ 1 := by
    rw [← (mem_ind.1 hI).2]; exact card_le_card inter_subset_left
  rw [ite_eq_right (by omega), mul_zero]

theorem Matches.coeff_one : (indCount G 1 : ℝ) = bk s 1 := by
  have p0 : bk s 0 = 1 := by simp [bk]
  have := h.defect_sum (k := 0) (by rw [p0]; exact one_pos)
  simp only [h.defect_zero, sum_const_zero] at this
  rw [indCount_zero, p0] at this
  norm_num at this
  linarith

/-- Sums against the defects of rank one vanish. -/
theorem Matches.defect_one (h1 : 0 < bk s 1) (f : V → ℝ) : ∑ v, f v * defect h 1 v = 0 := by
  have p0 : bk s 0 = 1 := by simp [bk]
  have := h.defect_step (k := 0) (by rw [p0]; exact one_pos) h1 f
  rw [this, signed_one]
  simp [h.defect_zero]

theorem Matches.coeff_two (h1 : 0 < bk s 1) : (indCount G 2 : ℝ) = bk s 2 := by
  have a := h.defect_sum h1
  have b := h.defect_one h1 (fun _ => 1)
  simp only [one_mul] at b
  rw [b, h.coeff_one] at a
  norm_num at a
  have : bk s 1 * bk s 2 / bk s 1 = bk s 2 := by field_simp
  linarith

/-- The third coefficients differ unless `G` is a union of complete graphs. -/
theorem Matches.coeff_three (hc : ¬ Cluster G) :
    0 < bk s 1 ∧ bk s 3 < (indCount G 3 : ℝ) := by
  obtain ⟨I, hi, hk, u, hu⟩ := FreeVolume.path_pair G hc
  have h1 : 0 < bk s 1 := by
    rw [← h.coeff_one]
    refine Nat.cast_pos.2 (card_pos.2 ⟨{u}, mem_ind.2 ⟨?_, card_singleton u⟩⟩)
    intro a ha b hb
    rw [mem_singleton.1 ha, mem_singleton.1 hb]; exact G.irrefl
  have h2 : 0 < bk s 2 := by
    rw [← h.coeff_two h1]
    exact Nat.cast_pos.2 (card_pos.2 ⟨I, mem_ind.2 ⟨hi, hk⟩⟩)
  have a := h.defect_sum h2
  have b := h.defect_step h1 h2 (fun _ => 1)
  rw [h.defect_one h1, zero_add] at b
  simp only [one_mul] at b
  have c : 0 < S G (fun _ => 1) (fun I => I.card = 1 + 1)
      (FreeVolume.signed G (fun _ => 1) (fun _ => 1)) := by
    have p := FreeVolume.excess_pos_of G (fun _ => 1) (fun _ => one_pos) 2 I hi hk u hu
    refine p.trans_le (le_of_eq ?_)
    refine S_congr (fun _ _ => Iff.rfl) fun I _ _ => ?_
    rw [FreeVolume.signed, FreeVolume.overlap]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with h2
    · rw [Nat.cast_sub (by omega)]; simp
    · rw [show (FreeVolume.hits G I u).card - 1 = 0 by omega]; simp
  rw [← b] at c
  change 0 < ∑ v, defect h 2 v at c
  rw [a, h.coeff_two h1] at c
  have e : bk s 2 * bk s (2 + 1) / bk s 2 = bk s 3 := by field_simp
  rw [e] at c
  refine ⟨h1, ?_⟩
  norm_num at c
  linarith

end matched

theorem NoComplete.not_cluster (nc : NoComplete G) [Nonempty V] : ¬ Cluster G := by
  intro hc
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨x, u, y, hxy, h1, h2, h3, _⟩ := nc v
  exact h3 (hc x u y h1.symm h2 hxy)

/-- The largest size of an independent set. -/
theorem exists_top (G : SimpleGraph V) : ∃ p, 0 < indCount G p ∧ ∀ k, p < k → indCount G k = 0 := by
  have hP : (univ.filter fun I : Finset V => Indep G I).Nonempty :=
    ⟨∅, by simp [indep_empty]⟩
  obtain ⟨I, hI, hmax⟩ := exists_max_image _ card hP
  refine ⟨I.card, card_pos.2 ⟨I, mem_ind.2 ⟨(mem_filter.1 hI).2, rfl⟩⟩, fun k hk => ?_⟩
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun J hJ => ?_)
  obtain ⟨h1, h2⟩ := mem_ind.1 hJ
  have := hmax J (mem_filter.2 ⟨mem_univ _, h1⟩)
  omega

theorem S_ranks {p : ℕ} (hp : ∀ k, p < k → indCount G k = 0) (t : ℝ) (φ : ℕ → ℝ) :
    S G (fun _ => t) (fun _ => True) (fun I => φ I.card) =
      ∑ k ∈ range (p + 1), φ k * (indCount G k * t ^ k) := by
  have m : ∀ I ∈ univ.filter (fun I : Finset V => Indep G I ∧ True), I.card ∈ range (p + 1) := by
    intro I hI
    by_contra hn
    have h0 := hp I.card (by simpa using hn)
    have : I ∈ ind G I.card := mem_ind.2 ⟨((mem_filter.1 hI).2).1, rfl⟩
    rw [card_eq_zero.1 h0] at this
    exact notMem_empty _ this
  have fib := (sum_fiberwise_of_maps_to m fun I => wt (fun _ => t) I * φ I.card).symm
  refine Eq.trans (sum_congr (by ext; simp) fun _ _ => rfl) (fib.trans ?_)
  refine sum_congr rfl fun k _ => ?_
  have : ∀ I ∈ (univ.filter fun I : Finset V => Indep G I ∧ True).filter (fun I => I.card = k),
      wt (fun _ => t) I * φ I.card = t ^ k * φ k := by
    intro I hI
    rw [(mem_filter.1 hI).2, wt, prod_const, (mem_filter.1 hI).2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have e : (univ.filter fun I : Finset V => Indep G I ∧ True).filter (fun I => I.card = k) =
      ind G k := by ext I; simp [ind]
  rw [e, indCount]; ring

theorem bnd_const (t : ℝ) : bnd G (fun _ => t) = ∑ v, t / (1 + cd G v * t) := by
  simp [bnd, sN, cd]

/-- **Padding.** After multiplication by a large power of `1 + s₀ X` the comparison holds. -/
theorem Matches.pad {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s) [Nonempty V]
    (nc : NoComplete G) {s₀ : ℝ} (hs : 0 < s₀) :
    ∃ R, ∀ r ≥ R, Cmp (lin s₀ ^ r * genA G) (lin s₀ ^ r * genB s) := by
  have hc := nc.not_cluster
  obtain ⟨h1, h3⟩ := h.coeff_three hc
  obtain ⟨p, hp, hp'⟩ := exists_top G
  have p3 : 3 ≤ p := by
    by_contra hn
    rw [hp' 3 (by omega), Nat.cast_zero] at h3
    exact absurd h3 (not_lt.2 (h.bk_nonneg 3))
  have mono := strictMonoOn_rayGap_nonneg G (fun _ => 1) (fun _ => one_pos) hc
  have gap (t : ℝ) (ht : 0 ≤ t) : rayGap G (fun _ => 1) t =
      (∑ k ∈ range (p + 1), (k : ℝ) * (indCount G k * t ^ k)) /
        (∑ k ∈ range (p + 1), (indCount G k * t ^ k : ℝ)) - ∑ v, t / (1 + cd G v * t) := by
    have e1 := S_ranks hp' t (fun k => (k : ℝ))
    have e2 := S_ranks hp' t (fun _ => 1)
    simp only [one_mul] at e2
    simp only [rayGap, mul_one, occ, Y, Z, bnd_const]
    rw [e1, e2]
  have Zpos (t : ℝ) (ht : 0 ≤ t) : 0 < ∑ k ∈ range (p + 1), (indCount G k * t ^ k : ℝ) := by
    have e2 := S_ranks hp' t (fun _ => 1)
    simp only [one_mul] at e2
    rw [← e2]; exact Z_pos (fun _ => ht)
  -- the independence number exceeds the number of cliques of the benchmark
  have hm : Fintype.card ι < p := by
    set g := rayGap G (fun _ => 1) 1 with hg
    have g0 : 0 < g := by
      have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_lt_one
      rwa [rayGap_zero] at this
    set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
    have n0 : 0 ≤ n := Nat.cast_nonneg _
    set t := max 1 (2 * n / g) with ht
    have t1 : 1 ≤ t := le_max_left _ _
    have t0 : 0 < t := by linarith
    have a := mono.monotoneOn (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 t0.le) t1
    rw [gap t t0.le] at a
    have b : (∑ k ∈ range (p + 1), (k : ℝ) * (indCount G k * t ^ k)) /
        (∑ k ∈ range (p + 1), (indCount G k * t ^ k : ℝ)) ≤ p := by
      rw [div_le_iff₀ (Zpos t t0.le), mul_sum]
      refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : k ≤ p := by simpa [Nat.lt_succ_iff] using hk
      exact_mod_cast this
    have c : (Fintype.card ι : ℝ) - n / t ≤ ∑ v, t / (1 + cd G v * t) := by
      have e := h.sum_eq (fun x => 1 / (x : ℝ))
      have e' : ∑ j, (s j : ℝ) * (1 / (s j : ℝ)) = Fintype.card ι := by
        rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun j _ => by
          have : (0 : ℝ) < s j := Nat.cast_pos.2 (h.pos j)
          field_simp)]
        simp
      rw [← e', ← e, hn]
      have e2 : ((Fintype.card V : ℕ) : ℝ) / t = ∑ _v : V, 1 / t := by simp [div_eq_mul_inv]
      rw [e2, ← sum_sub_distrib]
      refine sum_le_sum fun v _ => ?_
      have hv : (1 : ℝ) ≤ cd G v := by exact_mod_cast cd_pos v
      have : t / (1 + cd G v * t) - (1 / (cd G v : ℝ) - 1 / t) =
          (cd G v * (1 + cd G v * t) - t) / (cd G v * t * (1 + cd G v * t)) := by
        field_simp; ring
      have q : 0 ≤ (cd G v * (1 + cd G v * t) - t) / (cd G v * t * (1 + cd G v * t)) := by
        refine div_nonneg ?_ (by positivity)
        nlinarith [mul_le_mul hv hv zero_le_one (by linarith), mul_nonneg
          (by nlinarith : (0 : ℝ) ≤ cd G v * cd G v - 1) t0.le]
      linarith
    have d : n / t ≤ g / 2 := by
      rw [div_le_iff₀ t0]
      have : 2 * n / g ≤ t := le_max_right _ _
      rw [div_le_iff₀ g0] at this
      linarith
    have : (Fintype.card ι : ℝ) < p := by linarith
    exact_mod_cast this
  refine pad_large hs hm p3 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [genA_coeff, hp' i hi, Nat.cast_zero]
  · intro j hj; rw [genB_coeff]; exact esym_eq_zero (by rwa [card_univ])
  · intro i hi
    rw [genA_coeff, genB_coeff]
    interval_cases i
    · rw [indCount_zero]; simp [bk]
    · exact h.coeff_one
    · exact h.coeff_two h1
  · rw [genA_coeff, genA_coeff, genB_coeff, genB_coeff, indCount_zero]
    have : bk s 0 = 1 := by simp [bk]
    rw [this]; push_cast; linarith
  · rw [genA_coeff]; exact Nat.cast_pos.2 hp
  · rw [genB_coeff]; exact h.bk_pos le_rfl
  · intro τ hτ
    have g0 : 0 < rayGap G (fun _ => 1) τ := by
      have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hτ.le) hτ
      rwa [rayGap_zero] at this
    rw [gap τ hτ.le] at g0
    set A := ∑ k ∈ range (p + 1), (indCount G k * τ ^ k : ℝ) with hA
    set A' := ∑ k ∈ range (p + 1), (k : ℝ) * (indCount G k * τ ^ k) with hA'
    have pA : 0 < A := Zpos τ hτ.le
    obtain ⟨b1, b2⟩ := esym_eval (fun j => (s j : ℝ)) (t := τ) univ (fun j _ => by positivity) p
      (by rw [card_univ]; exact hm.le)
    have pB : 0 < ∏ j, (1 + (s j : ℝ) * τ) := prod_pos fun j _ => by positivity
    have e := h.sum_eq (fun x => τ / (1 + (x : ℝ) * τ))
    have e' : ∑ j, (s j : ℝ) * (τ / (1 + (s j : ℝ) * τ)) =
        ∑ j, (s j : ℝ) * τ / (1 + s j * τ) := sum_congr rfl fun j _ => by rw [mul_div_assoc]
    rw [e, e'] at g0
    have f : form (genA G).coeff (genB s).coeff p (fun i => τ ^ i) =
        A' * ∑ k ∈ range (p + 1), bk s k * τ ^ k -
          A * ∑ k ∈ range (p + 1), (k : ℝ) * (bk s k * τ ^ k) := by
      rw [form, hA, hA', sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [genA_coeff, genB_coeff]; ring
    change ∑ k ∈ range (p + 1), bk s k * τ ^ k = _ at b1
    change ∑ k ∈ range (p + 1), (k : ℝ) * (bk s k * τ ^ k) = _ at b2
    rw [f, b1, b2]
    have := mul_pos (mul_pos pA pB) g0
    refine this.trans_le (le_of_eq ?_)
    generalize ∏ j, (1 + (s j : ℝ) * τ) = B
    generalize ∑ j, (s j : ℝ) * τ / (1 + s j * τ) = E
    have : A * (A' / A) = A' := by field_simp
    linear_combination B * this

end FixedSize
