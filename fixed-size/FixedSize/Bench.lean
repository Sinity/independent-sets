import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary symmetric polynomials and the benchmark

`esym s T k` is the `k`-th elementary symmetric polynomial of the numbers `s i`, `i ∈ T`. For
positive sizes `s i` it counts the independent `k`-sets of a disjoint union of complete graphs.
-/

open Finset
open scoped Classical

noncomputable section

namespace FixedSize

variable {ι : Type*} (s : ι → ℝ)

def esym (T : Finset ι) (k : ℕ) : ℝ := ∑ A ∈ powersetCard k T, ∏ i ∈ A, s i

@[simp] theorem esym_zero (T : Finset ι) : esym s T 0 = 1 := by simp [esym]

theorem esym_empty_succ (k : ℕ) : esym s ∅ (k + 1) = 0 := by
  unfold esym
  rw [powersetCard_eq_empty.2 (by simp), sum_empty]

theorem esym_insert {T : Finset ι} {i : ι} (hi : i ∉ T) (k : ℕ) :
    esym s (insert i T) (k + 1) = esym s T (k + 1) + s i * esym s T k := by
  unfold esym
  rw [powersetCard_succ_insert hi, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun A hA => ?_
    rw [prod_insert fun h => hi ((mem_powersetCard.1 hA).1 h)]
  · intro A hA B hB h
    have ha : i ∉ A := fun h => hi ((mem_powersetCard.1 (mem_coe.1 hA)).1 h)
    have hb : i ∉ B := fun h => hi ((mem_powersetCard.1 (mem_coe.1 hB)).1 h)
    rw [← erase_insert ha, ← erase_insert hb]
    exact congrArg (fun X => X.erase i) h
  · rw [disjoint_left]
    intro A hA hB
    obtain ⟨B, _, rfl⟩ := mem_image.1 hB
    exact hi ((mem_powersetCard.1 hA).1 (mem_insert_self i B))

theorem esym_erase {T : Finset ι} {i : ι} (hi : i ∈ T) (k : ℕ) :
    esym s T (k + 1) = esym s (T.erase i) (k + 1) + s i * esym s (T.erase i) k := by
  conv_lhs => rw [← insert_erase hi]
  exact esym_insert s (notMem_erase i T) k

variable {s}

theorem esym_nonneg {T : Finset ι} (h : ∀ i ∈ T, 0 ≤ s i) (k : ℕ) : 0 ≤ esym s T k :=
  sum_nonneg fun _ hA => prod_nonneg fun i hi => h i ((mem_powersetCard.1 hA).1 hi)

theorem esym_pos {T : Finset ι} (h : ∀ i ∈ T, 0 < s i) {k : ℕ} (hk : k ≤ T.card) :
    0 < esym s T k :=
  sum_pos (fun _ hA => prod_pos fun i hi => h i ((mem_powersetCard.1 hA).1 hi))
    (powersetCard_nonempty.2 hk)

theorem esym_eq_zero {T : Finset ι} {k : ℕ} (hk : T.card < k) : esym s T k = 0 := by
  unfold esym
  rw [powersetCard_eq_empty.2 hk, sum_empty]

variable (s)

theorem esym_deriv (T : Finset ι) (k : ℕ) :
    (k + 1 : ℝ) * esym s T (k + 1) = ∑ i ∈ T, s i * esym s (T.erase i) k := by
  induction T using Finset.induction_on generalizing k with
  | empty => simp [esym_empty_succ]
  | insert j T hj ih =>
    rw [sum_insert hj, erase_insert hj, esym_insert s hj]
    have e : ∀ i ∈ T, (insert j T).erase i = insert j (T.erase i) := fun i hi =>
      erase_insert_of_ne (by rintro rfl; exact hj hi)
    rcases k with _ | k
    · have h0 := ih 0
      simp only [esym_zero, mul_one] at h0 ⊢
      push_cast at h0 ⊢
      linarith
    · have : ∑ i ∈ T, s i * esym s ((insert j T).erase i) (k + 1) =
          ∑ i ∈ T, s i * esym s (T.erase i) (k + 1) +
            s j * ∑ i ∈ T, s i * esym s (T.erase i) k := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        rw [e i hi, esym_insert s (fun h => hj (mem_of_mem_erase h))]
        ring
      rw [this, ← ih (k + 1), ← ih k]
      push_cast
      ring

/-- Log-concavity in the form needed for the induction. -/
theorem esym_logconcave (T : Finset ι) (h : ∀ i ∈ T, 0 ≤ s i) :
    ∀ i j : ℕ, i ≤ j → esym s T i * esym s T (j + 2) ≤ esym s T (i + 1) * esym s T (j + 1) := by
  induction T using Finset.induction_on with
  | empty => intro i j _; simp [esym_empty_succ]
  | insert a T ha ih =>
    have h' : ∀ i ∈ T, 0 ≤ s i := fun i hi => h i (mem_insert_of_mem hi)
    have ih := ih h'
    have ha0 : 0 ≤ s a := h a (mem_insert_self a T)
    have p := esym_nonneg h'
    intro i j hij
    rw [esym_insert s ha (j + 1), esym_insert s ha i, esym_insert s ha j]
    rcases i with _ | i
    · -- the first factor is one
      simp only [esym_zero]
      have h1 := ih 0 j (Nat.zero_le _)
      simp only [esym_zero] at h1
      have h2 : esym s T (j + 1) ≤ esym s T 1 * esym s T j + esym s T (j + 1) :=
        le_add_of_nonneg_left (mul_nonneg (p _) (p _))
      have h3 := mul_le_mul_of_nonneg_left h2 ha0
      have h4 := mul_nonneg (mul_nonneg ha0 ha0) (p j)
      nlinarith
    · rw [esym_insert s ha i]
      have h1 := ih (i + 1) j hij
      have h2 : esym s T i * esym s T (j + 2) ≤ esym s T (i + 2) * esym s T j := by
        have a1 := ih i j (by omega)
        rcases Nat.lt_or_ge (i + 1) j with hlt | hge
        · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          exact a1.trans (ih (i + 1) j (by omega))
        · obtain rfl : j = i + 1 := by omega
          linarith
      have h3 : esym s T i * esym s T (j + 1) ≤ esym s T (i + 1) * esym s T j := by
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact ih i j (by omega)
      have h4 := mul_le_mul_of_nonneg_left h2 ha0
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg ha0 ha0)
      nlinarith

/-- Leaving out a smaller number gives a larger ratio of consecutive coefficients. -/
theorem esym_ratio {T : Finset ι} (h : ∀ i ∈ T, 0 ≤ s i) {i j : ι} (hi : i ∈ T) (hj : j ∈ T)
    (hs : s i ≤ s j) (k : ℕ) :
    esym s (T.erase j) (k + 1) * esym s (T.erase i) k ≤
      esym s (T.erase i) (k + 1) * esym s (T.erase j) k := by
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  set R := (T.erase i).erase j with hR
  have hR' : (T.erase j).erase i = R := erase_right_comm
  have ei : j ∈ T.erase i := mem_erase.2 ⟨hij.symm, hj⟩
  have ej : i ∈ T.erase j := mem_erase.2 ⟨hij, hi⟩
  rcases k with _ | k
  · rw [esym_erase s ei 0, esym_erase s ej 0, hR', ← hR]
    simp only [esym_zero]
    linarith
  · rw [esym_erase s ei (k + 1), esym_erase s ej (k + 1), esym_erase s ei k, esym_erase s ej k,
      hR', ← hR]
    have hn : ∀ i ∈ R, 0 ≤ s i := fun i hi => h i (mem_of_mem_erase (mem_of_mem_erase hi))
    have l := esym_logconcave s R hn k k le_rfl
    have := mul_le_mul_of_nonneg_left l (sub_nonneg.2 hs)
    linarith

/-- The benchmark number of available vertices satisfies the mean-field inequality. -/
theorem bench_point (T : Finset ι) (h : ∀ i ∈ T, 0 < s i) {k : ℕ} (hk0 : 0 < k)
    (hk : k < T.card) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c * k * esym s T k = (k + 1) * esym s T (k + 1)) :
    (k : ℝ) ≤ ∑ i ∈ T, s i / (c + s i) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hB := esym_pos h hk.le
  have hn : ∀ i ∈ T, 0 ≤ s i := fun i hi => (h i hi).le
  set g : ι → ℝ := fun i => s i * (esym s (T.erase i) (l + 1) - c * esym s (T.erase i) l) with hg
  have g0 : ∑ i ∈ T, g i = 0 := by
    have e : ∑ i ∈ T, g i = ∑ i ∈ T, s i * esym s (T.erase i) (l + 1) -
        c * ∑ i ∈ T, s i * esym s (T.erase i) l := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [hg]; ring
    rw [e, ← esym_deriv, ← esym_deriv]
    push_cast at hc ⊢
    linarith
  have gs : 0 ≤ ∑ i ∈ T, g i / (c + s i) := by
    by_cases hP : (T.filter fun i => 0 < g i).Nonempty
    · obtain ⟨j, hj, hmax⟩ := exists_max_image _ s hP
      obtain ⟨hj, hgj⟩ := mem_filter.1 hj
      have hsj := h j hj
      have : ∑ i ∈ T, g i / (c + s j) ≤ ∑ i ∈ T, g i / (c + s i) := by
        refine sum_le_sum fun i hi => ?_
        have hsi := h i hi
        rcases lt_trichotomy (g i) 0 with hgi | hgi | hgi
        · have hle : s j ≤ s i := by
            by_contra hlt
            push Not at hlt
            have r := esym_ratio s hn hi hj hlt.le l
            have p1 : 0 < esym s (T.erase j) l := esym_pos (fun i hi => h i (mem_of_mem_erase hi))
              (by rw [card_erase_of_mem hj]; omega)
            have p2 : 0 < esym s (T.erase i) l := esym_pos (fun i hi => h i (mem_of_mem_erase hi))
              (by rw [card_erase_of_mem hi]; omega)
            have q1 : 0 < esym s (T.erase j) (l + 1) - c * esym s (T.erase j) l :=
              (mul_pos_iff_of_pos_left hsj).1 hgj
            have q2 : esym s (T.erase i) (l + 1) - c * esym s (T.erase i) l < 0 := by
              by_contra hh
              push Not at hh
              exact absurd (mul_nonneg hsi.le hh) (not_le.2 hgi)
            nlinarith [mul_pos q1 p2, mul_pos (neg_pos.2 q2) p1]
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        · rw [hgi]; simp
        · have hle := hmax i (mem_filter.2 ⟨hi, hgi⟩)
          exact div_le_div_of_nonneg_left hgi.le (by linarith) (by linarith)
      rwa [← sum_div, g0, zero_div] at this
    · have hall : ∀ i ∈ T, g i ≤ 0 := fun i hi => by
        by_contra hh
        exact hP ⟨i, mem_filter.2 ⟨hi, not_le.1 hh⟩⟩
      have hz := (sum_eq_zero_iff_of_nonpos hall).1 g0
      exact (sum_eq_zero fun i hi => by rw [hz i hi, zero_div]).ge
  have key : ∑ i ∈ T, g i / (c + s i) =
      esym s T (l + 1) * (∑ i ∈ T, s i / (c + s i) - ((l + 1 : ℕ) : ℝ)) := by
    have e1 := esym_deriv s T l
    rw [mul_sub, mul_comm _ (((l + 1 : ℕ) : ℝ)), Nat.cast_succ, e1, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := h i hi
    have hne : c + s i ≠ 0 := by positivity
    rw [esym_erase s hi l]
    simp only [hg]
    field_simp
    ring
  rw [key] at gs
  have := nonneg_of_mul_nonneg_right gs hB
  linarith

end FixedSize
