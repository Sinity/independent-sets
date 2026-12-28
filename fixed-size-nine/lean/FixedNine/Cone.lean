import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A cone of sequences

`Cn m E A` says that the first `m + 1` coefficients of `A` in the expansion by the series
`t ^ r (1 + t) ^ (E - r)` are nonnegative. The definition uses the operator `(1 + t) d/dt - E`, so no
binomial coefficients with real arguments are needed.
-/

open Finset

noncomputable section

namespace FixedSize.Cone

def dl (E : ℝ) (A : ℕ → ℝ) : ℕ → ℝ := fun k => (k + 1) * A (k + 1) - (E - k) * A k

def Cn : ℕ → ℝ → (ℕ → ℝ) → Prop
  | 0, _, A => 0 ≤ A 0
  | m + 1, E, A => 0 ≤ A 0 ∧ Cn m (E - 1) (dl E A)

/-- Multiplication by `t`. -/
def sh (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => A k

/-- Division by `1 + s t`. -/
def dv (s : ℝ) (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => A 0
  | k + 1 => A (k + 1) - s * dv s A k

theorem Cn.zero_le {m : ℕ} {E : ℝ} {A : ℕ → ℝ} (h : Cn m E A) : 0 ≤ A 0 := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

theorem Cn.weak {m : ℕ} : ∀ {E : ℝ} {A : ℕ → ℝ}, Cn (m + 1) E A → Cn m E A := by
  induction m with
  | zero => exact fun h => h.1
  | succ m ih => exact fun h => ⟨h.1, ih h.2⟩

theorem Cn.add {m : ℕ} : ∀ {E : ℝ} {A B : ℕ → ℝ}, Cn m E A → Cn m E B →
    Cn m E (fun k => A k + B k) := by
  induction m with
  | zero => exact fun a b => add_nonneg a b
  | succ m ih =>
    intro E A B a b
    refine ⟨add_nonneg a.1 b.1, ?_⟩
    have := ih a.2 b.2
    convert this using 1
    funext k; simp only [dl]; ring

theorem Cn.smul {m : ℕ} {c : ℝ} (hc : 0 ≤ c) : ∀ {E : ℝ} {A : ℕ → ℝ}, Cn m E A →
    Cn m E (fun k => c * A k) := by
  induction m with
  | zero => exact fun a => mul_nonneg hc a
  | succ m ih =>
    intro E A a
    refine ⟨mul_nonneg hc a.1, ?_⟩
    have := ih a.2
    convert this using 1
    funext k; simp only [dl]; ring

theorem Cn.zero (m : ℕ) : ∀ (E : ℝ), Cn m E (fun _ => 0) := by
  induction m with
  | zero => exact fun _ => le_rfl
  | succ m ih =>
    intro E
    refine ⟨le_rfl, ?_⟩
    convert ih (E - 1) using 1
    funext k; simp [dl]

theorem Cn.sum {ι : Type*} {m : ℕ} {E : ℝ} (T : Finset ι) (A : ι → ℕ → ℝ)
    (h : ∀ i ∈ T, Cn m E (A i)) : Cn m E (fun k => ∑ i ∈ T, A i k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Cn.zero m E
  | insert a T ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Cn.lower {m : ℕ} : ∀ {E E' : ℝ} {A : ℕ → ℝ}, Cn m E A → E' ≤ E → Cn m E' A := by
  induction m with
  | zero => exact fun h _ => h
  | succ m ih =>
    intro E E' A h hE
    refine ⟨h.1, ?_⟩
    have a := ih h.2 (by linarith : E' - 1 ≤ E - 1)
    have b := (ih h.weak (by linarith : E' - 1 ≤ E)).smul (by linarith : 0 ≤ E - E')
    convert a.add b using 1
    funext k; simp only [dl]; ring

theorem Cn.shift {m : ℕ} : ∀ {E : ℝ} {A : ℕ → ℝ}, Cn m E A → Cn m (E + 1) (sh A) := by
  induction m with
  | zero => exact fun _ => le_rfl
  | succ m ih =>
    intro E A h
    refine ⟨le_rfl, ?_⟩
    have a := ih h.2
    rw [sub_add_cancel] at a
    rw [add_sub_cancel_right]
    convert h.weak.add a using 1
    funext k
    cases k with
    | zero => simp [dl, sh]
    | succ k => simp only [dl, sh]; push_cast; ring

theorem dv_inv (s : ℝ) (A : ℕ → ℝ) (k : ℕ) : A k = dv s A k + s * sh (dv s A) k := by
  cases k with
  | zero => simp [dv, sh]
  | succ k => simp only [dv, sh]; ring

theorem dv_unique {s : ℝ} {A C : ℕ → ℝ} (h0 : C 0 = A 0) (h : ∀ k, C (k + 1) + s * C k = A (k + 1)) :
    C = dv s A := by
  funext k
  induction k with
  | zero => exact h0
  | succ k ih => rw [dv, ← ih, ← h k]; ring

theorem dv_comm (s p : ℝ) (A : ℕ → ℝ) : dv s (dv p A) = dv p (dv s A) := by
  symm
  apply dv_unique
  · rfl
  · intro k
    induction k with
    | zero => simp only [dv]; ring
    | succ k ih =>
      have e1 : dv p (dv s A) (k + 1 + 1) = dv s A (k + 1 + 1) - p * dv p (dv s A) (k + 1) := rfl
      have e2 : dv p A (k + 1 + 1) = A (k + 1 + 1) - p * dv p A (k + 1) := rfl
      have e3 : dv s A (k + 1 + 1) = A (k + 1 + 1) - s * dv s A (k + 1) := rfl
      have e4 : dv p (dv s A) (k + 1) = dv s A (k + 1) - p * dv p (dv s A) k := rfl
      rw [e1, e2, e3, ← ih]
      rw [e4]; ring

theorem dl_dv (E s : ℝ) (A : ℕ → ℝ) :
    dl (E - 1) (dv s A) = fun k => dv s (dl E A) k + (1 - s) * dv s (dv s A) k := by
  have key : (fun k => dl (E - 1) (dv s A) k - (1 - s) * dv s (dv s A) k) = dv s (dl E A) := by
    apply dv_unique
    · simp only [dl, dv]; push_cast; ring
    · intro k
      have a0 := dv_inv s A (k + 1 + 1)
      have a1 := dv_inv s A (k + 1)
      have a2 := dv_inv s (dv s A) (k + 1)
      simp only [sh] at a0 a1 a2
      simp only [dl]
      push_cast
      rw [a0, a1]
      linear_combination (1 - s) * a2
  funext k
  have := congrFun key k
  linarith

theorem Cn.div {m : ℕ} {s : ℝ} (h1 : s ≤ 1) : ∀ {E : ℝ} {A : ℕ → ℝ}, Cn m E A →
    Cn m (E - 1) (dv s A) := by
  induction m with
  | zero => exact fun h => h
  | succ m ih =>
    intro E A h
    refine ⟨h.1, ?_⟩
    rw [dl_dv]
    exact (ih h.2).add ((ih (ih h.weak)).smul (by linarith))

theorem Cn.nonneg {k : ℕ} : ∀ {E : ℝ} {A : ℕ → ℝ}, Cn k E A → (k : ℝ) ≤ E + 1 → 0 ≤ A k := by
  induction k with
  | zero => exact fun h _ => h
  | succ k ih =>
    intro E A h hE
    push_cast at hE
    have a := ih h.weak (by linarith)
    have b := ih h.2 (by linarith)
    simp only [dl] at b
    have : 0 ≤ ((k : ℝ) + 1) * A (k + 1) := by
      have := mul_nonneg (by linarith : 0 ≤ E - k) a; linarith
    exact nonneg_of_mul_nonneg_right this (by positivity)

theorem Cn.mono {k : ℕ} {E : ℝ} {A : ℕ → ℝ} (h : Cn (k + 1) E A) (hE : 2 * (k : ℝ) + 1 ≤ E) :
    A k ≤ A (k + 1) := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a := h.weak.nonneg (by linarith)
  have b := Cn.nonneg h.2 (by linarith)
  simp only [dl] at b
  have := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ E - k) a
  exact le_of_mul_le_mul_left (by linarith : ((k : ℝ) + 1) * A k ≤ (k + 1) * A (k + 1))
    (by positivity)

/-- Multiplication by `1 - t`. -/
def df (A : ℕ → ℝ) : ℕ → ℝ := fun k => A k - sh A k

theorem Cn.df_mono {i : ℕ} {E : ℝ} {A : ℕ → ℝ} (h : ∀ m, Cn m E A) (h1 : 2 * (i : ℝ) + 1 ≤ E)
    (h2 : E + 2 ≤ (E - 2 * i) ^ 2) : df A i ≤ df A (i + 1) := by
  cases i with
  | zero =>
    have a := (h 0).zero_le
    have b := (h 1).2.zero_le
    simp only [dl] at b
    push_cast at b h1 h2
    have : 2 ≤ E := by nlinarith
    simp only [df, sh]
    nlinarith
  | succ i =>
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    push_cast at h1 h2
    have x0 := (h i).nonneg (by linarith)
    have B : ∀ m, Cn m (E - 1) (dl E A) := fun m => (h (m + 1)).2
    have b0 := (B i).nonneg (by linarith)
    have c0 := ((B (i + 1)).2 : Cn i _ _).nonneg (by linarith)
    set x := A i
    have e1 : ((i : ℝ) + 1) * A (i + 1) = (E - i) * x + dl E A i := by simp only [dl, x]; ring
    have e2 : ((i : ℝ) + 2) * A (i + 1 + 1) = (E - (i + 1)) * A (i + 1) + dl E A (i + 1) := by
      simp only [dl]; push_cast; ring
    have e3 : ((i : ℝ) + 1) * dl E A (i + 1) = (E - 1 - i) * dl E A i + dl (E - 1) (dl E A) i := by
      simp only [dl]; push_cast; ring
    set b := dl E A i
    set c := dl (E - 1) (dl E A) i
    simp only [df, sh]
    have goal : 0 ≤ ((i : ℝ) + 1) * (i + 2) * (A (i + 1 + 1) - 2 * A (i + 1) + x) := by
      have : ((i : ℝ) + 1) * (i + 2) * (A (i + 1 + 1) - 2 * A (i + 1) + x) =
          ((E - 2 * (i + 1)) ^ 2 - (E + 2)) * x + (2 * E - 4 * (i + 1) - 2) * b + c := by
        linear_combination ((i : ℝ) + 1) * e2 + (E - 3 * i - 5) * e1 + e3
      rw [this]
      have := mul_nonneg (by linarith : 0 ≤ (E - 2 * ((i : ℝ) + 1)) ^ 2 - (E + 2)) x0
      have := mul_nonneg (by linarith : 0 ≤ 2 * E - 4 * ((i : ℝ) + 1) - 2) b0
      linarith
    have := nonneg_of_mul_nonneg_right goal (by positivity)
    linarith

/-- Nonnegative and increasing up to `k`. -/
def Up (k : ℕ) (A : ℕ → ℝ) : Prop := 0 ≤ A 0 ∧ ∀ i < k, A i ≤ A (i + 1)

theorem Up.add {k : ℕ} {A B : ℕ → ℝ} (a : Up k A) (b : Up k B) : Up k (fun i => A i + B i) :=
  ⟨add_nonneg a.1 b.1, fun i hi => add_le_add (a.2 i hi) (b.2 i hi)⟩

theorem Up.sum {ι : Type*} {k : ℕ} (T : Finset ι) (A : ι → ℕ → ℝ) (h : ∀ i ∈ T, Up k (A i)) :
    Up k (fun n => ∑ i ∈ T, A i n) :=
  ⟨sum_nonneg fun i hi => (h i hi).1, fun n hn => sum_le_sum fun i hi => (h i hi).2 n hn⟩

theorem Up.le {k : ℕ} {A : ℕ → ℝ} (h : Up k A) {i : ℕ} (hi : i ≤ k) : 0 ≤ A i ∧ A i ≤ A k := by
  constructor
  · induction i with
    | zero => exact h.1
    | succ i ih => exact (ih (by omega)).trans (h.2 i (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact (ih ⟨h.1, fun j hj => h.2 j (by omega)⟩).trans (h.2 (i + d) (by omega))

theorem Cn.up {k : ℕ} {W : ℝ} {A : ℕ → ℝ} (h : ∀ m, Cn m (W - 2) A) (hW : 2 * (k : ℝ) + 1 ≤ W) :
    Up k A := by
  refine ⟨(h 0).zero_le, fun i hi => (h (i + 1)).mono ?_⟩
  have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
  linarith

theorem Cn.up_df {k : ℕ} {W : ℝ} {A : ℕ → ℝ} (h : ∀ m, Cn m (W - 3) A) (hW : 2 * (k : ℝ) + 2 ≤ W)
    (h2 : W - 1 ≤ (W - 2 * k - 1) ^ 2) : Up k (df A) := by
  refine ⟨by simpa [df, sh] using (h 0).zero_le, fun i hi => df_mono h ?_ ?_⟩
  · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    linarith
  · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    have : (W - 2 * k - 1) ^ 2 ≤ (W - 3 - 2 * i) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

/-- The first two hits of a centre. -/
theorem triple_up {k : ℕ} {W s p q : ℝ} {A : ℕ → ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : p ≤ 1)
    (hq : q ≤ 1) (h : ∀ m, Cn m (W - s) A) (hW : 2 * (k : ℝ) + 2 ≤ W)
    (h2 : W - 1 ≤ (W - 2 * k - 1) ^ 2) :
    Up k (fun n => dv p A n + dv q A n - dv s A n) := by
  have part (r : ℝ) (hr : r ≤ 1) (m : ℕ) : Cn m (W - 2) (sh (dv 1 (dv r A))) :=
    ((((h m).div hr).div le_rfl).shift).lower (by linarith)
  have X (m : ℕ) : Cn m (W - 3) (dv 1 (dv s A)) := (((h m).div hs').div le_rfl).lower (by linarith)
  have split (r : ℝ) (n : ℕ) : dv r A n = dv 1 A n + (1 - r) * sh (dv 1 (dv r A)) n := by
    have a := dv_inv 1 (dv r A) n
    have b := dv_inv r (dv 1 A) n
    rw [← dv_comm] at b
    linarith
  have e : (fun n => dv p A n + dv q A n - dv s A n) = fun n =>
      ((1 - p) * sh (dv 1 (dv p A)) n + (1 - q) * sh (dv 1 (dv q A)) n +
        2 * s * sh (dv 1 (dv s A)) n) + df (dv 1 (dv s A)) n := by
    funext n
    have a := dv_inv 1 (dv s A) n
    have b := dv_inv s (dv 1 A) n
    rw [← dv_comm] at b
    rw [split p n, split q n]
    simp only [df]
    linarith
  rw [e]
  refine Up.add (Cn.up (fun m => ?_) (by linarith)) (Cn.up_df X hW h2)
  exact (((part p hp m).smul (by linarith)).add ((part q hq m).smul (by linarith))).add
    ((part s hs' m).smul (by linarith))

end FixedSize.Cone
