import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplication by linear factors

`Cmp A B` compares ratios of consecutive coefficients. It is preserved by a factor `1 + s X`, and
under conditions on the ends of `A` and `B` it holds after multiplication by a large power.
-/

open Finset Polynomial Filter Topology

noncomputable section

namespace FixedSize

def Cmp (A B : ℝ[X]) : Prop := ∀ k, A.coeff k * B.coeff (k + 1) ≤ A.coeff (k + 1) * B.coeff k

/-- Nonnegative coefficients. -/
def NN (A : ℝ[X]) : Prop := ∀ k, 0 ≤ A.coeff k

/-- The nonzero coefficients form an initial interval. -/
def Init (A : ℝ[X]) : Prop := ∀ k, A.coeff k = 0 → A.coeff (k + 1) = 0

/-- The factor belonging to a complete graph on `s` vertices. -/
def lin (s : ℝ) : ℝ[X] := 1 + C s * X

theorem lin_coeff_succ (s : ℝ) (A : ℝ[X]) (k : ℕ) :
    (lin s * A).coeff (k + 1) = A.coeff (k + 1) + s * A.coeff k := by
  rw [lin, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]

theorem lin_coeff_zero (s : ℝ) (A : ℝ[X]) : (lin s * A).coeff 0 = A.coeff 0 := by
  rw [lin, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero,
    add_zero]

theorem NN.lin_mul {A : ℝ[X]} (h : NN A) {s : ℝ} (hs : 0 ≤ s) : NN (lin s * A) := by
  rintro (_ | k)
  · rw [lin_coeff_zero]; exact h 0
  · rw [lin_coeff_succ]; exact add_nonneg (h _) (mul_nonneg hs (h _))

theorem Init.lin_mul {A : ℝ[X]} (h : Init A) (h' : NN A) {s : ℝ} (hs : 0 ≤ s) :
    Init (lin s * A) := by
  rintro (_ | k) hk
  · rw [lin_coeff_zero] at hk
    rw [lin_coeff_succ, hk, h 0 hk]; simp
  · rw [lin_coeff_succ] at hk ⊢
    have h1 : A.coeff (k + 1) = 0 := by
      have := h' (k + 1); have := mul_nonneg hs (h' k); linarith
    rw [h1, h _ h1]; simp

/-- **Lemma 11.** A linear factor preserves the comparison. -/
theorem Cmp.lin_mul {A B : ℝ[X]} (h : Cmp A B) (hA : NN A) (hB : NN B) (hi : Init B) {s : ℝ}
    (hs : 0 ≤ s) : Cmp (lin s * A) (lin s * B) := by
  rintro (_ | k)
  · rw [lin_coeff_zero, lin_coeff_zero, lin_coeff_succ, lin_coeff_succ]
    have := h 0
    linarith
  · simp only [lin_coeff_succ]
    have h1 := h (k + 1)
    have h2 := h k
    have h3 : A.coeff k * B.coeff (k + 1 + 1) ≤ A.coeff (k + 1 + 1) * B.coeff k := by
      rcases (hB (k + 1)).eq_or_lt with h0 | h0
      · rw [hi _ h0.symm, mul_zero]; exact mul_nonneg (hA _) (hB _)
      · refine le_of_mul_le_mul_left ?_ h0
        have a1 := mul_le_mul_of_nonneg_right h2 (hB (k + 1 + 1))
        have a2 := mul_le_mul_of_nonneg_right h1 (hB k)
        linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hs
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs hs)
    linarith

theorem lin_pow_coeff (s : ℝ) (r k : ℕ) : (lin s ^ r).coeff k = r.choose k * s ^ k := by
  induction r generalizing k with
  | zero => rcases k with _ | k <;> simp [coeff_one]
  | succ r ih =>
    rw [pow_succ']
    rcases k with _ | k
    · rw [lin_coeff_zero, ih]; simp
    · rw [lin_coeff_succ, ih, ih, Nat.choose_succ_succ]
      push_cast; ring

/-- The coefficient of `X^(k-i)` in `(1 + s X)^r`. -/
def bin (s : ℝ) (r k i : ℕ) : ℝ := if i ≤ k then r.choose (k - i) * s ^ (k - i) else 0

theorem coeff_pad (s : ℝ) (r : ℕ) {A : ℝ[X]} {p : ℕ} (hp : ∀ i, p < i → A.coeff i = 0) (k : ℕ) :
    (lin s ^ r * A).coeff k = ∑ i ∈ range (p + 1), A.coeff i * bin s r k i := by
  have hA : A = ∑ i ∈ range (p + 1), C (A.coeff i) * X ^ i := by
    ext n
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq (range (p + 1)) n]
    split_ifs with h
    · rfl
    · exact hp n (by simpa using h)
  conv_lhs => rw [hA]
  rw [mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', bin]
  simp only [lin_pow_coeff]

/-- The common shape of the binomial terms. -/
def shp (s : ℝ) (p x z i : ℕ) : ℝ :=
  (1 / s) ^ i * x.descFactorial i * z.descFactorial (p - i)

theorem shp_nonneg {s : ℝ} (hs : 0 < s) (p x z i : ℕ) : 0 ≤ shp s p x z i := by
  unfold shp; positivity

theorem bin_upper {s : ℝ} (hs : 0 < s) {r p k z i : ℕ} (h : k + 1 + z = r + p + 1) (hi : i ≤ p) :
    ((k + 1).factorial * z.factorial : ℝ) * bin s r (k + 1) i =
      r.factorial * s ^ (k + 1) * (((z : ℝ) - p + i) * shp s p (k + 1) z i) := by
  unfold bin shp
  by_cases h1 : i ≤ k + 1
  swap
  · rw [ite_eq_right h1, Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp
  rw [ite_eq_left h1]
  by_cases h2 : p - i ≤ z
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.descFactorial_eq_zero_iff_lt.2 (by omega : z < p - i)]
    simp
  obtain ⟨u, hu⟩ : ∃ u, k + 1 = i + u := ⟨k + 1 - i, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, z = (p - i) + e := ⟨z - (p - i), by omega⟩
  have ez : (z : ℝ) - p + i = e := by
    have : z + i = p + e := by omega
    have : (z : ℝ) + i = p + e := by exact_mod_cast this
    linarith
  have f1 := Nat.factorial_mul_descFactorial h1
  have f2 := Nat.factorial_mul_descFactorial h2
  rw [show k + 1 - i = u by omega] at f1 ⊢
  rw [show z - (p - i) = e by omega] at f2
  rw [ez, ← f1, ← f2]
  have ps : s ^ (k + 1) = s ^ i * s ^ u := by rw [hu, pow_add]
  rw [ps]
  have key : (r.choose u : ℝ) * u.factorial * e.factorial = r.factorial * e := by
    rcases e with _ | e
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · have c := Nat.choose_mul_factorial_mul_factorial (by omega : u ≤ r)
      rw [show r - u = e by omega] at c
      rw [← c, Nat.factorial_succ]; push_cast; ring
  have si : s ^ i * (1 / s) ^ i = 1 := by rw [← mul_pow]; field_simp; simp
  push_cast
  linear_combination ((k + 1).descFactorial i * z.descFactorial (p - i) * s ^ u : ℝ) * key -
    ((k + 1).descFactorial i * z.descFactorial (p - i) * s ^ u * r.factorial * e : ℝ) * si

theorem bin_lower {s : ℝ} (hs : 0 < s) {r p k z i : ℕ} (h : k + 1 + z = r + p + 1) (hi : i ≤ p) :
    ((k + 1).factorial * z.factorial : ℝ) * bin s r k i =
      r.factorial * s ^ k * ((((k + 1 : ℕ) : ℝ) - i) * shp s p (k + 1) z i) := by
  unfold bin shp
  by_cases h1 : i ≤ k
  swap
  · rw [ite_eq_right h1]
    rcases Nat.lt_or_ge (k + 1) i with h3 | h3
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h3]; simp
    · obtain rfl : i = k + 1 := by omega
      simp
  rw [ite_eq_left h1]
  by_cases h2 : p - i ≤ z
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.descFactorial_eq_zero_iff_lt.2 (by omega : z < p - i)]
    simp
  obtain ⟨u, hu⟩ : ∃ u, k = i + u := ⟨k - i, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, z = (p - i) + e := ⟨z - (p - i), by omega⟩
  have ex : ((k + 1 : ℕ) : ℝ) - i = u + 1 := by rw [hu]; push_cast; ring
  have f1 := Nat.factorial_mul_descFactorial (by omega : i ≤ k + 1)
  have f2 := Nat.factorial_mul_descFactorial h2
  rw [show k + 1 - i = u + 1 by omega] at f1
  rw [show z - (p - i) = e by omega] at f2
  rw [show k - i = u by omega, ex, ← f1, ← f2]
  have ps : s ^ k = s ^ i * s ^ u := by rw [hu, pow_add]
  rw [ps]
  have key : (r.choose u : ℝ) * u.factorial * e.factorial = r.factorial := by
    have c := Nat.choose_mul_factorial_mul_factorial (by omega : u ≤ r)
    rw [show r - u = e by omega] at c
    exact_mod_cast c
  have si : s ^ i * (1 / s) ^ i = 1 := by rw [← mul_pow]; field_simp; simp
  rw [Nat.factorial_succ]
  push_cast
  linear_combination ((k + 1).descFactorial i * z.descFactorial (p - i) * s ^ u * (u + 1) : ℝ) * key -
    ((k + 1).descFactorial i * z.descFactorial (p - i) * s ^ u * r.factorial * (u + 1) : ℝ) * si

/-- The quadratic form behind the comparison. -/
def form (a b : ℕ → ℝ) (p : ℕ) (T : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (p + 1), ∑ j ∈ range (p + 1), ((i : ℝ) - j) * (a i * b j) * (T i * T j)

theorem pad_identity {s : ℝ} (hs : 0 < s) {A B : ℝ[X]} {p : ℕ} (hA : ∀ i, p < i → A.coeff i = 0)
    (hB : ∀ i, p < i → B.coeff i = 0) {r k z : ℕ} (h : k + 1 + z = r + p + 1) :
    ((k + 1).factorial * z.factorial : ℝ) ^ 2 *
      ((lin s ^ r * A).coeff (k + 1) * (lin s ^ r * B).coeff k -
        (lin s ^ r * A).coeff k * (lin s ^ r * B).coeff (k + 1)) =
    r.factorial ^ 2 * s ^ (k + 1) * s ^ k * (r + 1) *
      form A.coeff B.coeff p (shp s p (k + 1) z) := by
  simp only [coeff_pad s r hA, coeff_pad s r hB, form]
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hi : i ≤ p := by simpa [Nat.lt_succ_iff] using hi
  have hj : j ≤ p := by simpa [Nat.lt_succ_iff] using hj
  have u1 := bin_upper hs h hi
  have u2 := bin_upper hs h hj
  have l1 := bin_lower hs h hi
  have l2 := bin_lower hs h hj
  have e : ((k + 1 : ℕ) : ℝ) + z = r + p + 1 := by exact_mod_cast h
  set F := ((k + 1).factorial * z.factorial : ℝ)
  set Ui := shp s p (k + 1) z i
  set Uj := shp s p (k + 1) z j
  calc F ^ 2 * (A.coeff i * bin s r (k + 1) i * (B.coeff j * bin s r k j) -
        A.coeff i * bin s r k i * (B.coeff j * bin s r (k + 1) j))
      = A.coeff i * B.coeff j * ((F * bin s r (k + 1) i) * (F * bin s r k j) -
          (F * bin s r k i) * (F * bin s r (k + 1) j)) := by ring
    _ = A.coeff i * B.coeff j * (r.factorial ^ 2 * s ^ (k + 1) * s ^ k * Ui * Uj *
          (((i : ℝ) - j) * (((k + 1 : ℕ) : ℝ) + z - p))) := by rw [u1, u2, l1, l2]; ring
    _ = _ := by rw [e]; ring

/-! ### Limits -/

/-- A finite sum whose terms are asymptotic to multiples of a nonnegative sequence. -/
theorem eventually_sum_nonneg {ι : Type*} (S : Finset ι) (t : ι → ℕ → ℝ) (L : ι → ℝ) (M : ℕ → ℝ)
    (hM : ∀ n, 0 ≤ M n) (hL : 0 < ∑ i ∈ S, L i)
    (h : ∀ i ∈ S, ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 (L i)) ∧ ∀ᶠ n in atTop, t i n = θ n * M n) :
    ∀ᶠ n in atTop, 0 ≤ ∑ i ∈ S, t i n := by
  choose! θ h1 h2 using h
  have l := tendsto_finsetSum S h1
  have e : ∀ᶠ n in atTop, ∀ i ∈ S, t i n = θ i n * M n := (Finset.eventually_all S).2 h2
  filter_upwards [l.eventually (lt_mem_nhds hL), e] with n p q
  rw [sum_congr rfl q, ← sum_mul]
  exact mul_nonneg p.le (hM n)

section limits

variable {x z : ℕ → ℕ} {ζ : ℝ}

theorem sub_ratio (hS : Tendsto (fun n => ((x n + z n : ℕ) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / ((x n + z n : ℕ) : ℝ)) atTop (𝓝 ζ)) (l : ℕ) :
    Tendsto (fun n => ((x n - l : ℕ) : ℝ) / ((x n + z n : ℕ) : ℝ)) atTop (𝓝 ζ) := by
  have h0 : Tendsto (fun n => (l : ℝ) / ((x n + z n : ℕ) : ℝ)) atTop (𝓝 0) :=
    hS.const_div_atTop _
  have h1 := hx.sub h0
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 hx (fun n => ?_) (fun n => ?_)
  · simp only
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : x n ≤ (x n - l) + l := by omega
    have : (x n : ℝ) ≤ ((x n - l : ℕ) : ℝ) + l := by exact_mod_cast this
    linarith
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)

theorem desc_ratio (hS : Tendsto (fun n => ((x n + z n : ℕ) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / ((x n + z n : ℕ) : ℝ)) atTop (𝓝 ζ)) (i : ℕ) :
    Tendsto (fun n => ((x n).descFactorial i : ℝ) / ((x n + z n : ℕ) : ℝ) ^ i) atTop
      (𝓝 (ζ ^ i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := (sub_ratio hS hx i).mul ih
    rw [pow_succ']
    refine this.congr fun n => ?_
    rw [Nat.descFactorial_succ, pow_succ']
    push_cast
    rw [div_mul_div_comm]

theorem other_ratio (hS : Tendsto (fun n => ((x n + z n : ℕ) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / ((x n + z n : ℕ) : ℝ)) atTop (𝓝 ζ)) :
    Tendsto (fun n => ((z n + x n : ℕ) : ℝ)) atTop atTop ∧
    Tendsto (fun n => (z n : ℝ) / ((z n + x n : ℕ) : ℝ)) atTop (𝓝 (1 - ζ)) := by
  have hS' : Tendsto (fun n => ((z n + x n : ℕ) : ℝ)) atTop atTop :=
    hS.congr fun n => by rw [Nat.add_comm]
  refine ⟨hS', ?_⟩
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hx
  refine h1.congr' ?_
  filter_upwards [hS.eventually_gt_atTop 0] with n hn
  rw [Nat.add_comm (z n)]
  field_simp
  push_cast; ring

/-- If `x` is much smaller than `z`, the terms decrease fast. -/
theorem shp_up {s : ℝ} (hs : 0 < s) (hS : Tendsto (fun n => ((x n + z n : ℕ) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / ((x n + z n : ℕ) : ℝ)) atTop (𝓝 0)) {p i : ℕ} (hi : i < p) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, shp s p (x n) (z n) (i + 1) = ε n * shp s p (x n) (z n) i := by
  obtain ⟨hS', hz⟩ := other_ratio hS hx
  have h1 := sub_ratio hS hx i
  have h2 := sub_ratio hS' hz (p - (i + 1))
  rw [sub_zero] at h2
  refine ⟨fun n => (((x n - i : ℕ) : ℝ) / ((x n + z n : ℕ) : ℝ)) /
    (s * (((z n - (p - (i + 1)) : ℕ) : ℝ) / ((z n + x n : ℕ) : ℝ))), ?_, ?_⟩
  · have := h1.div (h2.const_mul s) (by simpa using hs.ne')
    rwa [zero_div] at this
  · filter_upwards [hS.eventually_gt_atTop 0, h2.eventually (lt_mem_nhds zero_lt_one)] with n p1 p2
    rw [Nat.add_comm (z n)] at p2 ⊢
    have p3 : (0 : ℝ) < ((z n - (p - (i + 1)) : ℕ) : ℝ) := by
      by_contra h
      have h0 : ((z n - (p - (i + 1)) : ℕ) : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h0, zero_div] at p2; exact lt_irrefl _ p2
    unfold shp
    rw [Nat.descFactorial_succ, show p - i = (p - (i + 1)) + 1 by omega, Nat.descFactorial_succ]
    push_cast
    rw [pow_succ]
    have p4 : (x n + z n : ℝ) ≠ 0 := by push_cast at p1; exact p1.ne'
    field_simp

/-- If `z` is much smaller than `x`, the terms increase fast. -/
theorem shp_down {s : ℝ} (hs : 0 < s) (hS : Tendsto (fun n => ((x n + z n : ℕ) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / ((x n + z n : ℕ) : ℝ)) atTop (𝓝 1)) {p i : ℕ} (hi : i < p) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, shp s p (x n) (z n) i = ε n * shp s p (x n) (z n) (i + 1) := by
  obtain ⟨hS', hz⟩ := other_ratio hS hx
  have h1 := sub_ratio hS hx i
  have h2 := sub_ratio hS' hz (p - (i + 1))
  rw [sub_self] at h2
  refine ⟨fun n => (s * (((z n - (p - (i + 1)) : ℕ) : ℝ) / ((z n + x n : ℕ) : ℝ))) /
    (((x n - i : ℕ) : ℝ) / ((x n + z n : ℕ) : ℝ)), ?_, ?_⟩
  · have := (h2.const_mul s).div h1 one_ne_zero
    rwa [mul_zero, zero_div] at this
  · filter_upwards [hS.eventually_gt_atTop 0, h1.eventually (lt_mem_nhds zero_lt_one)] with n p1 p2
    rw [Nat.add_comm (z n)]
    have p3 : (0 : ℝ) < ((x n - i : ℕ) : ℝ) := by
      by_contra h
      have h0 : ((x n - i : ℕ) : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h0, zero_div] at p2; exact lt_irrefl _ p2
    unfold shp
    rw [Nat.descFactorial_succ, show p - i = (p - (i + 1)) + 1 by omega, Nat.descFactorial_succ]
    push_cast
    rw [pow_succ]
    have p4 : (x n + z n : ℝ) ≠ 0 := by push_cast at p1; exact p1.ne'
    field_simp

/-- Relative size with respect to a fixed index `q`. -/
def Rel (T : ℕ → ℕ → ℝ) (q i : ℕ) : Prop := ∃ ε : ℕ → ℝ,
  Tendsto ε atTop (𝓝 (if i = q then 1 else 0)) ∧ ∀ᶠ n in atTop, T n i = ε n * T n q

theorem Rel.self (T : ℕ → ℕ → ℝ) (q : ℕ) : Rel T q q :=
  ⟨fun _ => 1, by simp, Eventually.of_forall fun n => (one_mul _).symm⟩

theorem rel_up {T : ℕ → ℕ → ℝ} {p : ℕ} (h : ∀ i < p, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, T n (i + 1) = ε n * T n i) (q d : ℕ) (hd : q + d ≤ p) : Rel T q (q + d) := by
  induction d with
  | zero => exact Rel.self T q
  | succ d ih =>
    obtain ⟨ε, h1, h2⟩ := ih (by omega)
    obtain ⟨δ, h3, h4⟩ := h (q + d) (by omega)
    refine ⟨fun n => δ n * ε n, ?_, ?_⟩
    · rw [ite_eq_right (by omega)]
      simpa using h3.mul h1
    · filter_upwards [h2, h4] with n a b
      rw [← add_assoc, b, a]; ring

theorem rel_down {T : ℕ → ℕ → ℝ} {p : ℕ} (h : ∀ i < p, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, T n i = ε n * T n (i + 1)) (i d : ℕ) (hd : i + d ≤ p) : Rel T (i + d) i := by
  induction d generalizing i with
  | zero => exact Rel.self T i
  | succ d ih =>
    obtain ⟨ε, h1, h2⟩ := ih (i + 1) (by omega)
    obtain ⟨δ, h3, h4⟩ := h i (by omega)
    rw [show i + 1 + d = i + (d + 1) by omega] at h1 h2
    refine ⟨fun n => δ n * ε n, ?_, ?_⟩
    · rw [ite_eq_right (by omega)]
      simpa using h3.mul h1
    · filter_upwards [h2, h4] with n a b
      rw [b, a]; ring

theorem Rel.term {T : ℕ → ℕ → ℝ} {q q' i j : ℕ} (h : Rel T q i) (h' : Rel T q' j) (c : ℝ) :
    ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 (c * ((if i = q then 1 else 0) * (if j = q' then 1 else 0)))) ∧
      ∀ᶠ n in atTop, c * (T n i * T n j) = θ n * (T n q * T n q') := by
  obtain ⟨ε, h1, h2⟩ := h
  obtain ⟨δ, h3, h4⟩ := h'
  refine ⟨fun n => c * (ε n * δ n), (h1.mul h3).const_mul c, ?_⟩
  filter_upwards [h2, h4] with n a b
  rw [a, b]; ring

theorem form_antisymm (a b : ℕ → ℝ) (p : ℕ) (T : ℕ → ℝ) :
    2 * form a b p T = ∑ q ∈ range (p + 1) ×ˢ range (p + 1),
      ((q.1 : ℝ) - q.2) * (a q.1 * b q.2 - a q.2 * b q.1) * (T q.1 * T q.2) := by
  have e : form a b p T = ∑ i ∈ range (p + 1), ∑ j ∈ range (p + 1),
      ((j : ℝ) - i) * (a j * b i) * (T j * T i) := by rw [form, sum_comm]
  rw [two_mul]
  nth_rewrite 1 [e]
  unfold form
  rw [sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **Positivity along a sequence.** -/
theorem form_eventually {s : ℝ} (hs : 0 < s) {a b : ℕ → ℝ} {p m : ℕ} (hmp : m < p) (hp : 3 ≤ p)
    (h2 : ∀ i ≤ 2, a i = b i) (h3 : 0 < a 3 * b 0 - a 0 * b 3) (hbm : ∀ j, m < j → b j = 0)
    (hap : 0 < a p) (hb : 0 < b m)
    (hW : ∀ τ : ℝ, 0 < τ → 0 < form a b p (fun i => τ ^ i))
    (hS : Tendsto (fun n => ((x n + z n : ℕ) : ℝ)) atTop atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / ((x n + z n : ℕ) : ℝ)) atTop (𝓝 ζ)) (h0 : 0 ≤ ζ)
    (h1 : ζ ≤ 1) : ∀ᶠ n in atTop, 0 ≤ form a b p (shp s p (x n) (z n)) := by
  rcases h0.eq_or_lt with rfl | h0
  · -- the terms `(3, 0)` and `(0, 3)` dominate
    have up := rel_up (T := fun n => shp s p (x n) (z n)) (fun i hi => shp_up hs hS hx hi)
    have r0 (i : ℕ) (hi : i ≤ p) : Rel (fun n => shp s p (x n) (z n)) 0 i := by
      have := up 0 i (by omega); rwa [zero_add] at this
    have r3 (i : ℕ) (hi : i ≤ p) (h : 3 ≤ i) : Rel (fun n => shp s p (x n) (z n)) 3 i := by
      have := up 3 (i - 3) (by omega); rwa [show 3 + (i - 3) = i by omega] at this
    have key := eventually_sum_nonneg (range (p + 1) ×ˢ range (p + 1))
      (fun q n => ((q.1 : ℝ) - q.2) * (a q.1 * b q.2 - a q.2 * b q.1) *
        (shp s p (x n) (z n) q.1 * shp s p (x n) (z n) q.2))
      (fun q => 3 * (a 3 * b 0 - a 0 * b 3) *
        ((if q = (3, 0) then 1 else 0) + (if q = (0, 3) then 1 else 0)))
      (fun n => shp s p (x n) (z n) 3 * shp s p (x n) (z n) 0)
      (fun n => mul_nonneg (shp_nonneg hs _ _ _ _) (shp_nonneg hs _ _ _ _)) ?_ ?_
    · filter_upwards [key] with n hn
      rw [← form_antisymm] at hn
      linarith
    · rw [← mul_sum, sum_add_distrib, sum_ite_eq', sum_ite_eq',
        ite_eq_left (by simp; omega), ite_eq_left (by simp; omega)]
      linarith
    · rintro ⟨i, j⟩ hq
      obtain ⟨hi, hj⟩ := mem_product.1 hq
      have hi : i ≤ p := by simpa [Nat.lt_succ_iff] using hi
      have hj : j ≤ p := by simpa [Nat.lt_succ_iff] using hj
      simp only [Prod.mk.injEq]
      by_cases i3 : 3 ≤ i
      · obtain ⟨θ, t1, t2⟩ := (r3 i hi i3).term (r0 j hj)
          (((i : ℝ) - j) * (a i * b j - a j * b i))
        refine ⟨θ, ?_, t2⟩
        convert t1 using 2
        by_cases e1 : i = 3 <;> by_cases e2 : j = 0
        · subst e1; subst e2; norm_num
        · have : ¬ (i = 0) := by omega
          simp [e1, e2]
        · have : ¬ (i = 0) := by omega
          simp [e1, e2, this]
        · have : ¬ (i = 0) := by omega
          simp [e1, e2, this]
      · by_cases j3 : 3 ≤ j
        · obtain ⟨θ, t1, t2⟩ := (r3 j hj j3).term (r0 i hi)
            (((i : ℝ) - j) * (a i * b j - a j * b i))
          refine ⟨θ, ?_, ?_⟩
          · convert t1 using 2
            have i3' : i ≠ 3 := by omega
            by_cases e1 : j = 3 <;> by_cases e2 : i = 0
            · subst e1; subst e2; norm_num; ring
            · simp [e1, e2, i3']
            · simp [e1, e2, i3']
            · simp [e1, e2, i3']
          · filter_upwards [t2] with n hn
            rw [← hn]; ring
        · refine ⟨fun _ => 0, ?_, Eventually.of_forall fun n => ?_⟩
          · have i3' : i ≠ 3 := by omega
            have j3' : j ≠ 3 := by omega
            simp [i3', j3']
          · simp only
            rw [h2 i (by omega), h2 j (by omega)]; ring
  rcases h1.eq_or_lt with rfl | h1
  · -- the term `(p, m)` dominates
    have dn := rel_down (T := fun n => shp s p (x n) (z n)) (fun i hi => shp_down hs hS hx hi)
    have r (q i : ℕ) (hi : i ≤ q) (hq : q ≤ p) : Rel (fun n => shp s p (x n) (z n)) q i := by
      have := dn i (q - i) (by omega); rwa [show i + (q - i) = q by omega] at this
    have key := eventually_sum_nonneg (range (p + 1) ×ˢ range (p + 1))
      (fun q n => ((q.1 : ℝ) - q.2) * (a q.1 * b q.2) *
        (shp s p (x n) (z n) q.1 * shp s p (x n) (z n) q.2))
      (fun q => if q = (p, m) then ((p : ℝ) - m) * (a p * b m) else 0)
      (fun n => shp s p (x n) (z n) p * shp s p (x n) (z n) m)
      (fun n => mul_nonneg (shp_nonneg hs _ _ _ _) (shp_nonneg hs _ _ _ _)) ?_ ?_
    · filter_upwards [key] with n hn
      rwa [sum_product] at hn
    · rw [sum_ite_eq', ite_eq_left (by simp; omega)]
      have : (m : ℝ) < p := by exact_mod_cast hmp
      exact mul_pos (by linarith) (mul_pos hap hb)
    · rintro ⟨i, j⟩ hq
      obtain ⟨hi, hj⟩ := mem_product.1 hq
      have hi : i ≤ p := by simpa [Nat.lt_succ_iff] using hi
      simp only [Prod.mk.injEq]
      by_cases jm : j ≤ m
      · obtain ⟨θ, t1, t2⟩ := (r p i hi le_rfl).term (r m j jm hmp.le)
          (((i : ℝ) - j) * (a i * b j))
        refine ⟨θ, ?_, t2⟩
        convert t1 using 2
        by_cases e1 : i = p <;> by_cases e2 : j = m
        · subst e1; subst e2; simp
        · simp [e1, e2]
        · simp [e1, e2]
        · simp [e1, e2]
      · refine ⟨fun _ => 0, ?_, Eventually.of_forall fun n => ?_⟩
        · have : j ≠ m := by omega
          simp [this]
        · simp only
          rw [hbm j (by omega)]; ring
  · -- both parameters are comparable
    obtain ⟨hS', hz⟩ := other_ratio hS hx
    set τ := ζ / (s * (1 - ζ)) with hτ
    have q0 : 0 < 1 - ζ := by linarith
    have hτ0 : 0 < τ := by positivity
    have lim (i : ℕ) (hi : i ≤ p) : Tendsto (fun n => shp s p (x n) (z n) i /
        ((x n + z n : ℕ) : ℝ) ^ p) atTop (𝓝 ((1 - ζ) ^ p * τ ^ i)) := by
      have l := ((desc_ratio hS hx i).mul (desc_ratio hS' hz (p - i))).const_mul ((1 / s) ^ i)
      have e : (1 / s) ^ i * (ζ ^ i * (1 - ζ) ^ (p - i)) = (1 - ζ) ^ p * τ ^ i := by
        obtain ⟨d, rfl⟩ : ∃ d, p = i + d := ⟨p - i, by omega⟩
        rw [hτ, Nat.add_sub_cancel_left, pow_add, div_pow, div_pow, mul_pow]
        field_simp; simp
      rw [e] at l
      refine l.congr fun n => ?_
      rw [Nat.add_comm (z n), shp]
      obtain ⟨d, rfl⟩ : ∃ d, p = i + d := ⟨p - i, by omega⟩
      rw [Nat.add_sub_cancel_left, pow_add, div_mul_div_comm, mul_div_assoc']
      congr 1; ring
    have pos : 0 < ∑ q ∈ range (p + 1) ×ˢ range (p + 1), ((q.1 : ℝ) - q.2) * (a q.1 * b q.2) *
        ((1 - ζ) ^ p * τ ^ q.1 * ((1 - ζ) ^ p * τ ^ q.2)) := by
      have w := mul_pos (pow_pos (pow_pos q0 p) 2) (hW τ hτ0)
      refine w.trans_le (le_of_eq ?_)
      rw [form, sum_product, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have key := eventually_sum_nonneg (range (p + 1) ×ˢ range (p + 1))
      (fun q n => ((q.1 : ℝ) - q.2) * (a q.1 * b q.2) *
        (shp s p (x n) (z n) q.1 * shp s p (x n) (z n) q.2)) _
      (fun n => (((x n + z n : ℕ) : ℝ) ^ p) ^ 2) (fun n => by positivity) pos ?_
    · filter_upwards [key] with n hn
      rwa [sum_product] at hn
    · rintro ⟨i, j⟩ hq
      obtain ⟨hi, hj⟩ := mem_product.1 hq
      have hi : i ≤ p := by simpa [Nat.lt_succ_iff] using hi
      have hj : j ≤ p := by simpa [Nat.lt_succ_iff] using hj
      refine ⟨_, ((lim i hi).mul (lim j hj)).const_mul (((i : ℝ) - j) * (a i * b j)), ?_⟩
      filter_upwards [hS.eventually_gt_atTop 0] with n hn
      field_simp

end limits

/-- **Lemma 12.** The comparison holds after multiplication by a large power of `1 + s X`. -/
theorem pad_large {s : ℝ} (hs : 0 < s) {A B : ℝ[X]} {p m : ℕ} (hmp : m < p) (hp : 3 ≤ p)
    (hA : ∀ i, p < i → A.coeff i = 0) (hB : ∀ j, m < j → B.coeff j = 0)
    (h2 : ∀ i ≤ 2, A.coeff i = B.coeff i)
    (h3 : 0 < A.coeff 3 * B.coeff 0 - A.coeff 0 * B.coeff 3)
    (hap : 0 < A.coeff p) (hb : 0 < B.coeff m)
    (hW : ∀ τ : ℝ, 0 < τ → 0 < form A.coeff B.coeff p (fun i => τ ^ i)) :
    ∃ R, ∀ r ≥ R, Cmp (lin s ^ r * A) (lin s ^ r * B) := by
  by_contra hcon
  unfold Cmp at hcon
  push Not at hcon
  choose r hr k hk using hcon
  have hB' : ∀ i, p < i → B.coeff i = 0 := fun i hi => hB i (by omega)
  have k2 (n : ℕ) : 2 ≤ k n := by
    by_contra h
    have e (l : ℕ) (hl : l ≤ 2) : (lin s ^ r n * A).coeff l = (lin s ^ r n * B).coeff l := by
      rw [coeff_pad s _ hA, coeff_pad s _ hB']
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ≤ l
      · rw [h2 i (by omega)]
      · rw [bin, ite_eq_right hi, mul_zero, mul_zero]
    have := hk n
    rw [e _ (by omega), e _ (by omega), mul_comm] at this
    exact lt_irrefl _ this
  have kr (n : ℕ) : k n ≤ r n + p := by
    by_contra h
    have e (F : ℝ[X]) (hF : ∀ i, p < i → F.coeff i = 0) : (lin s ^ r n * F).coeff (k n + 1) = 0 := by
      rw [coeff_pad s _ hF]
      refine sum_eq_zero fun i hi => ?_
      have hi : i ≤ p := by simpa [Nat.lt_succ_iff] using hi
      rw [bin, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have := hk n
    rw [e A hA, e B hB'] at this
    simp at this
  let x : ℕ → ℕ := fun n => k n + 1
  let z : ℕ → ℕ := fun n => r n + p - k n
  have hxz (n : ℕ) : x n + z n = r n + p + 1 := by have := kr n; simp only [x, z]; omega
  have hS : Tendsto (fun n => ((x n + z n : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have := hr n
    exact Nat.cast_le.2 (by rw [hxz]; omega)
  have mem (n : ℕ) : (x n : ℝ) / ((x n + z n : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right _ _) (by positivity)⟩
  obtain ⟨ζ, hζ, φ, hφ, lim⟩ := isCompact_Icc.tendsto_subseq mem
  have ev := form_eventually (x := x ∘ φ) (z := z ∘ φ) hs hmp hp h2 h3 hB hap hb hW
    (hS.comp hφ.tendsto_atTop) lim hζ.1 hζ.2
  obtain ⟨n, hn⟩ := ev.exists
  have id := pad_identity hs hA hB' (hxz (φ n))
  have neg := hk (φ n)
  have p1 : 0 < ((k (φ n) + 1).factorial * (z (φ n)).factorial : ℝ) ^ 2 := by positivity
  have p2 : 0 ≤ ((r (φ n)).factorial ^ 2 * s ^ (k (φ n) + 1) * s ^ k (φ n) * (r (φ n) + 1) : ℝ) *
      form A.coeff B.coeff p (shp s p (k (φ n) + 1) (z (φ n))) :=
    mul_nonneg (by positivity) hn
  rw [← id] at p2
  have := nonneg_of_mul_nonneg_right p2 p1
  linarith

end FixedSize
