import FixedSize.Levels
import Mathlib.Tactic.IntervalCases

/-!
# The cost of a private pair in the two-class argument
-/

noncomputable section

namespace FixedSize.TwoClass

/-- The positive part of the increment of `V - U`. -/
def cst (U V : ℕ → ℝ) (h : ℕ) : ℝ := max 0 (V h - U h - (V (h - 1) - U (h - 1)))

theorem cst_nonneg (U V : ℕ → ℝ) (h : ℕ) : 0 ≤ cst U V h := le_max_left _ _

namespace Par

variable {p : Par} {U V : ℕ → ℝ}

/-- The largest cost, per choice of the second vertex and per removed vertex. -/
def s0 (p : Par) : ℝ := p.S / p.d

theorem s0_nonneg : 0 ≤ p.s0 := div_nonneg p.S_nonneg p.d_pos.le

theorem Wts.cst_le (w : Wts p U V) {h : ℕ} (hh : h ≤ p.k) : cst U V h ≤ (p.k - 1) * p.S := by
  have := mul_nonneg (by linarith [p.k1] : 0 ≤ (p.k : ℝ) - 1) p.S_nonneg
  refine max_le this ?_
  rcases h with _ | h
  · simpa using this
  · exact w.step h hh

/-- Cost per incidence with a large class. -/
def Co (p : Par) (U V : ℕ → ℝ) (h : ℕ) : ℝ := p.b * (cst U V h / p.d)

theorem Co_nonneg (h : ℕ) : 0 ≤ p.Co U V h :=
  mul_nonneg p.b_pos.le (div_nonneg (cst_nonneg _ _ _) p.d_pos.le)

/-- `x (1 + x) / (N + x) ≤ 2 / (N + 1)`. -/
theorem ratio_bound : p.b * p.s0 * (p.N - 1) ≤ 2 / (p.N + 1) := by
  have hx := p.hx; have hx1 := p.hx1; have N2 := p.N2; have ha := p.ha
  have e : p.b * p.s0 * (p.N - 1) = p.x * (1 + p.x) / (p.N + p.x) := by
    unfold s0 S d
    rw [p.hb]
    have : p.N - 1 ≠ 0 := by linarith
    have : p.N + p.x ≠ 0 := by linarith
    field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - p.x) (by linarith : 0 ≤ p.N - 1),
    mul_nonneg hx.le (mul_nonneg (by linarith : 0 ≤ 1 - p.x) (by linarith : 0 ≤ p.N - 1))]

theorem S_le : p.S * (p.N ^ 2 - 1) ≤ 1 := by
  have hx := p.hx; have hx1 := p.hx1; have N2 := p.N2
  unfold S
  rw [div_mul_eq_mul_div, div_le_one (mul_pos (by linarith) (by linarith))]
  have : p.x ^ 2 * (p.N + 1) ≤ p.N + p.x := by
    have h1 : p.x ^ 2 ≤ p.x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (h1.trans hx1) (by linarith : 0 ≤ p.N)]
  nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ p.N - 1)]

theorem as0 : p.a * p.s0 * (p.N ^ 2 - 1) ≤ 1 := by
  have hx := p.hx; have hx1 := p.hx1; have N2 := p.N2; have ha := p.ha
  have e : p.a * p.s0 * (p.N ^ 2 - 1) = p.x * (p.N + 1) / (p.N + p.x) := by
    unfold s0 S d
    have : p.N - 1 ≠ 0 := by linarith
    have : p.N + p.x ≠ 0 := by linarith
    field_simp
    ring
  rw [e, div_le_one (by linarith)]
  nlinarith

variable (hk : 3 ≤ p.k)
include hk

theorem k3 : (3 : ℝ) ≤ p.k ∧ (4 : ℝ) ≤ p.N := by
  have : (3 : ℝ) ≤ p.k := by exact_mod_cast hk
  exact ⟨this, by linarith [p.hkN']⟩

theorem Wts.Co_le (w : Wts p U V) {h : ℕ} (hh : h ≤ p.k) :
    p.Co U V h * (p.N ^ 2 - 1) ≤ 2 * (p.k - 1) := by
  obtain ⟨k3, N4⟩ := k3 hk
  have a1 : p.Co U V h ≤ (p.k - 1) * (p.b * p.s0) := by
    unfold Co s0
    have := div_le_div_of_nonneg_right (w.cst_le hh) p.d_pos.le
    calc _ ≤ p.b * ((p.k - 1) * p.S / p.d) := mul_le_mul_of_nonneg_left this p.b_pos.le
      _ = _ := by ring
  have a2 := ratio_bound (p := p)
  rw [le_div_iff₀ (by linarith)] at a2
  have a3 : p.b * p.s0 * (p.N ^ 2 - 1) ≤ 2 := by nlinarith
  calc _ ≤ (p.k - 1) * (p.b * p.s0) * (p.N ^ 2 - 1) :=
        mul_le_mul_of_nonneg_right a1 (by nlinarith)
    _ = (p.k - 1) * (p.b * p.s0 * (p.N ^ 2 - 1)) := by ring
    _ ≤ (p.k - 1) * 2 := mul_le_mul_of_nonneg_left a3 (by linarith)
    _ = _ := by ring

theorem Wts.U_half (w : Wts p U V) {h : ℕ} (hh : h ≤ p.k) : 1 / 2 ≤ U h ∧ V h ≤ 2 * U h := by
  have h1 := w.V_ge h hh
  have h2 := w.V_le h hh
  have hx := p.hx; have hx1 := p.hx1
  have u0 : 0 < U h := by
    by_contra hu
    push Not at hu
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + p.x) hu
    linarith
  have := mul_le_mul_of_nonneg_right (by linarith : 1 + p.x ≤ 2) u0.le
  constructor <;> linarith

theorem Wts.Co_one (w : Wts p U V) {h : ℕ} (hh : h ≤ p.k) : p.Co U V h ≤ U h := by
  obtain ⟨k3, N4⟩ := k3 hk
  refine le_trans ?_ (w.U_half hk hh).1
  have := w.Co_le hk hh
  have hN := p.hkN'
  have q : 0 < p.N ^ 2 - 1 := by nlinarith
  refine le_of_mul_le_mul_right (this.trans ?_) q
  nlinarith

/-- The lower bound for `U` at a level with positive cost. -/
theorem Wts.U_low (w : Wts p U V) {h : ℕ} (hh : h ≤ p.k) (h0 : 0 < cst U V h) :
    p.k * (p.N ^ 2 - 1) - (p.k : ℝ) ^ 2 / 4 ≤ (2 * p.k - h) * U h * (p.N ^ 2 - 1) := by
  obtain ⟨k3, N4⟩ := k3 hk
  rcases h with _ | h
  · simp [cst] at h0
  have h1 : 0 < V (h + 1) - U (h + 1) - (V h - U h) := by
    unfold cst at h0
    rcases lt_max_iff.1 h0 with h | h
    · exact absurd h (lt_irrefl _)
    · simpa using h
  have a := w.low h hh h1
  have q : 0 < p.N ^ 2 - 1 := by nlinarith
  have b := mul_le_mul_of_nonneg_right a q.le
  have h' : ((h : ℝ) + 1) ≤ p.k := by exact_mod_cast hh
  have h0' : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have c : ((h : ℝ) + 1) * (p.k - (h + 1)) * (p.S * (p.N ^ 2 - 1)) ≤ (p.k : ℝ) ^ 2 / 4 := by
    have c1 := mul_le_mul_of_nonneg_left (S_le (p := p))
      (mul_nonneg (by linarith) (by linarith) : 0 ≤ ((h : ℝ) + 1) * (p.k - (h + 1)))
    nlinarith [sq_nonneg ((p.k : ℝ) - 2 * (h + 1))]
  push_cast
  linarith

theorem Wts.Co_two (w : Wts p U V) {h : ℕ} (hh : h ≤ p.k) (h2 : 2 ≤ h) :
    2 * p.Co U V h ≤ U h := by
  obtain ⟨k3, N4⟩ := k3 hk
  have hN := p.hkN'
  have u := (w.U_half hk hh).1
  rcases (cst_nonneg U V h).eq_or_lt with h0 | h0
  · unfold Co; rw [← h0]; simp; linarith
  have a := w.U_low hk hh h0
  have c := w.Co_le hk hh
  have q : 0 < p.N ^ 2 - 1 := by nlinarith
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have a' : (2 * p.k - h) * U h * (p.N ^ 2 - 1) ≤ (2 * p.k - 2) * U h * (p.N ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) q.le
  have M : (p.k : ℝ) ^ 2 + 2 * p.k ≤ p.N ^ 2 - 1 := by nlinarith
  have z : 8 * ((p.k : ℝ) - 1) ^ 2 ≤ p.k * (p.N ^ 2 - 1) - (p.k : ℝ) ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left M (by linarith : (0 : ℝ) ≤ p.k)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p.k - 3) (sq_nonneg ((p.k : ℝ) - 3)),
      sq_nonneg ((p.k : ℝ) - 3)]
  have p0 : 0 < (2 * (p.k : ℝ) - 2) * (p.N ^ 2 - 1) := mul_pos (by linarith) q
  refine le_of_mul_le_mul_left ?_ p0
  have := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 2 * (2 * (p.k : ℝ) - 2))
  nlinarith

theorem Wts.Co_three (w : Wts p U V) {h : ℕ} (hh : h ≤ p.k) (h3 : 3 ≤ h) :
    3 * p.Co U V h ≤ U h := by
  obtain ⟨k3, N4⟩ := k3 hk
  have hN := p.hkN'
  have u := (w.U_half hk hh).1
  rcases (cst_nonneg U V h).eq_or_lt with h0 | h0
  · unfold Co; rw [← h0]; simp; linarith
  have a := w.U_low hk hh h0
  have c := w.Co_le hk hh
  have q : 0 < p.N ^ 2 - 1 := by nlinarith
  have h3' : (3 : ℝ) ≤ h := by exact_mod_cast h3
  have a' : (2 * p.k - h) * U h * (p.N ^ 2 - 1) ≤ (2 * p.k - 3) * U h * (p.N ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) q.le
  have M : (p.k : ℝ) ^ 2 + 2 * p.k ≤ p.N ^ 2 - 1 := by nlinarith
  have z : 6 * ((p.k : ℝ) - 1) * (2 * p.k - 3) ≤ p.k * (p.N ^ 2 - 1) - (p.k : ℝ) ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_left M (by linarith : (0 : ℝ) ≤ p.k)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p.k - 3) (sq_nonneg ((p.k : ℝ) - 47 / 10)),
      sq_nonneg ((p.k : ℝ) - 472 / 100)]
  have p0 : 0 < (2 * (p.k : ℝ) - 3) * (p.N ^ 2 - 1) := mul_pos (by linarith) q
  refine le_of_mul_le_mul_left ?_ p0
  have := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 3 * (2 * (p.k : ℝ) - 3))
  nlinarith

omit hk in
theorem vol_le : p.s0 * (p.a * p.m + p.b * p.n - p.b) ≤ 2 / (p.N + 1) := by
  refine le_trans ?_ (ratio_bound (p := p))
  have : p.a * p.m + p.b * p.n - p.b ≤ p.b * (p.N - 1) := by
    unfold N; rw [p.hb]
    nlinarith [mul_nonneg (mul_pos p.ha p.hx).le (Nat.cast_nonneg (α := ℝ) p.m)]
  calc _ ≤ p.s0 * (p.b * (p.N - 1)) := mul_le_mul_of_nonneg_left this s0_nonneg
    _ = _ := by ring

/-- Two marks at one centre. -/
theorem mark_two : p.s0 * (p.a * p.m + p.b * p.n - p.b) + (p.k - 2) * p.s0 * p.a ≤ 1 / 2 := by
  obtain ⟨k3, N4⟩ := k3 hk
  have hN := p.hkN'
  have a := vol_le (p := p)
  have b := mul_le_mul_of_nonneg_left (as0 (p := p)) (by linarith : 0 ≤ (p.k : ℝ) - 2)
  have q : 0 < p.N ^ 2 - 1 := by nlinarith
  rw [le_div_iff₀ (by linarith)] at a
  refine le_of_mul_le_mul_right ?_ q
  nlinarith [sq_nonneg (p.N - 3), mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ p.N - 1)]

/-- One mark together with one direct payment. -/
theorem Wts.mark_one (w : Wts p U V) {h : ℕ} (hh : h ≤ p.k) :
    p.Co U V h + p.s0 * (p.a * p.m + p.b * p.n - p.b) ≤ 1 := by
  obtain ⟨k3, N4⟩ := k3 hk
  have hN := p.hkN'
  have a := vol_le (p := p)
  have c := w.Co_le hk hh
  have q : 0 < p.N ^ 2 - 1 := by nlinarith
  rw [le_div_iff₀ (by linarith)] at a
  refine le_of_mul_le_mul_right ?_ q
  nlinarith [sq_nonneg (p.N - 2), mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ p.N - 1)]

end Par

end FixedSize.TwoClass
