import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The scalar inequalities for one vertex of a path or an even cycle

`s` is the activity of the vertex, `a, d` are the activities of its two neighbors and `b, c` their
effective activities as seen from the vertex. The number `r` is the product of the eigenvalue
ratios around the cycle, and `r = 0` for a path.
-/

noncomputable section
namespace DaviesKangOccupancy
namespace Cyc

/-- the part of the row sum that belongs to the edge to the left. -/
def rowA (a b c s : ℝ) : ℝ := ((1 + b) * (1 + c) + s) / (1 + c) * (a + 1 + c + s)

/-- the part of the row sum that belongs to the edge to the right. -/
def rowB (b c s d : ℝ) : ℝ := ((1 + b) * (1 + c) + s) / (1 + b) * (d + s * c / (1 + c))

theorem rowA_pos {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    0 < rowA a b c s := by unfold rowA; positivity

theorem rowB_nonneg {b c s d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    0 ≤ rowB b c s d := by unfold rowB; positivity

/-- The row sum is at most `H D L / T - D b c / T`. -/
theorem row_le {a b c s d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s) (hab : b ≤ a)
    (hcd : c ≤ d) :
    rowA a b c s + rowB b c s d ≤
      ((1 + b) * (1 + c) + s) * ((1 + a + s + d) * (1 + b + c) - b * c) /
        ((1 + b) * (1 + c)) := by
  unfold rowA rowB
  have h1 : 0 < 1 + b := by linarith
  have h2 : 0 < 1 + c := by linarith
  rw [← sub_nonneg]
  have e : ((1 + b) * (1 + c) + s) * ((1 + a + s + d) * (1 + b + c) - b * c) /
        ((1 + b) * (1 + c)) - (((1 + b) * (1 + c) + s) / (1 + c) * (a + 1 + c + s) +
        ((1 + b) * (1 + c) + s) / (1 + b) * (d + s * c / (1 + c))) =
      ((1 + b) * (1 + c) + s) * ((a - b) * c + (d - c) * b) / ((1 + b) * (1 + c)) := by
    field_simp
    ring
  rw [e]
  have := mul_nonneg (sub_nonneg.2 hab) hc
  have := mul_nonneg (sub_nonneg.2 hcd) hb
  positivity

/-- `H - D L / T` in the form used below. -/
theorem H_sub {a b c s d : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (1 + a + s + d) - ((1 + b) * (1 + c) + s) * (1 + b + c) / ((1 + b) * (1 + c)) =
      (a - b) + (d - c) + s * (b * c / ((1 + b) * (1 + c))) := by
  have h1 : 0 < 1 + b := by linarith
  have h2 : 0 < 1 + c := by linarith
  field_simp
  ring

/-- `1/(u-t) + m²/t ≥ (1+m)²/u`. -/
theorem split_ge {u t m : ℝ} (ht : 0 < t) (htu : t < u) :
    (1 + m) ^ 2 / u ≤ 1 / (u - t) + m ^ 2 / t := by
  have h1 : 0 < u - t := by linarith
  have h2 : 0 < u := by linarith
  rw [← sub_nonneg]
  have e : 1 / (u - t) + m ^ 2 / t - (1 + m) ^ 2 / u =
      (t - m * (u - t)) ^ 2 / (u * t * (u - t)) := by
    field_simp
    ring
  rw [e]; positivity

/-- The inequality behind the factor `(1+r)/(1-r)`. -/
theorem key {b c t : ℝ} (ht : 0 < t) (htb : t < b) (htc : t < c) :
    2 * (1 + b + c) / ((1 + b) * (1 + c)) <
      1 / (c - t) + 1 / (b - t) + b * c / ((1 + b) * (1 + c)) / t := by
  have hb : 0 < b := ht.trans htb
  have hc : 0 < c := ht.trans htc
  set P := b * c / ((1 + b) * (1 + c)) with hP
  have hP0 : 0 < P := by positivity
  have hP1 : P < 1 := by
    rw [hP, div_lt_one (by positivity)]; nlinarith
  set g := Real.sqrt P with hg
  have hg0 : 0 < g := Real.sqrt_pos.2 hP0
  have hgg : g ^ 2 = P := Real.sq_sqrt hP0.le
  have hg1 : g < 1 := by nlinarith
  have hL : 2 * (1 + b + c) / ((1 + b) * (1 + c)) = 2 * (1 - g ^ 2) := by
    rw [hgg, hP]; field_simp; ring
  have h1 := split_ge (m := 2 / 3 * g) ht htc
  have h2 := split_ge (m := 2 / 3 * g) ht htb
  have hm : (2 / 3 * g) ^ 2 / t + (2 / 3 * g) ^ 2 / t ≤ P / t := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [← hgg]; nlinarith [sq_nonneg g]
  -- `1/b + 1/c ≥ 2/g - 2`
  have h3 : 2 / g - 2 ≤ 1 / b + 1 / c := by
    have e : (1 / b + 1) * (1 / c + 1) = 1 / P := by rw [hP]; field_simp
    have e' : (1 / g) ^ 2 = 1 / P := by rw [← hgg]; field_simp
    have hu : 0 < 1 / b + 1 := by positivity
    have hv : 0 < 1 / c + 1 := by positivity
    have hw : 0 < 1 / g := by positivity
    have : 2 * (1 / g) ≤ (1 / b + 1) + (1 / c + 1) := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [sq_nonneg ((1 / b + 1) - (1 / c + 1))]
    have e2 : 2 / g = 2 * (1 / g) := by ring
    rw [e2]; linarith
  have h4 : (1 + 2 / 3 * g) ^ 2 * (2 / g - 2) ≤
      (1 + 2 / 3 * g) ^ 2 / c + (1 + 2 / 3 * g) ^ 2 / b := by
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 + 2 / 3 * g))
    refine this.trans (le_of_eq ?_)
    ring
  have h5 : 2 * (1 - g ^ 2) < (1 + 2 / 3 * g) ^ 2 * (2 / g - 2) := by
    rw [← sub_pos]
    have e : (1 + 2 / 3 * g) ^ 2 * (2 / g - 2) - 2 * (1 - g ^ 2) =
        2 * (1 - g) * (1 + g / 3 - 5 / 9 * g ^ 2) / g := by
      field_simp
      ring
    rw [e]
    have : 0 < 1 + g / 3 - 5 / 9 * g ^ 2 := by nlinarith
    have : 0 < 1 - g := by linarith
    positivity
  rw [hL]
  linarith

/-- The row bound with the cycle factor. The hypotheses `hl`, `hr` come from removing a neighbor
from the independent set. -/
theorem row_cycle {a b c d s r : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hl : r * ((1 + b) * (1 + c) + s) * (1 + a + s) ≤ (1 - r) * s * ((a - b) * c))
    (hr : r * ((1 + b) * (1 + c) + s) * (1 + d + s) ≤ (1 - r) * s * ((d - c) * b))
    (hab : b ≤ a) (hcd : c ≤ d) :
    (1 + r) * (rowA a b c s + rowB b c s d) < (1 - r) * (1 + a + s + d) ^ 2 := by
  set D := (1 + b) * (1 + c) + s with hD
  have hD0 : 0 < D := by positivity
  have hr1' : 0 < 1 - r := by linarith
  set t := r * D / ((1 - r) * s) with ht
  have ht0 : 0 < t := by positivity
  have htr : r * D = t * ((1 - r) * s) := by rw [ht]; field_simp
  have hu : 0 < (1 - r) * s := by positivity
  have ha0 : 0 < a := hb.trans_le hab
  have hd0 : 0 < d := hc.trans_le hcd
  have hl' : t * (1 + a + s) ≤ (a - b) * c := by
    rw [htr] at hl
    have : (1 - r) * s * (t * (1 + a + s)) ≤ (1 - r) * s * ((a - b) * c) := by linarith
    exact le_of_mul_le_mul_left this hu
  have hr' : t * (1 + d + s) ≤ (d - c) * b := by
    rw [htr] at hr
    have : (1 - r) * s * (t * (1 + d + s)) ≤ (1 - r) * s * ((d - c) * b) := by linarith
    exact le_of_mul_le_mul_left this hu
  have hl2 : t * (1 + b + s) ≤ (a - b) * (c - t) := by nlinarith
  have hr2 : t * (1 + c + s) ≤ (d - c) * (b - t) := by nlinarith
  have htc : t < c := by
    by_contra h
    have : (a - b) * (c - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : 0 < t * (1 + b + s) := by positivity
    linarith
  have htb : t < b := by
    by_contra h
    have : (d - c) * (b - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : 0 < t * (1 + c + s) := by positivity
    linarith
  have hct : 0 < c - t := by linarith
  have hbt : 0 < b - t := by linarith
  have ha1 : t * s * (1 / (c - t)) ≤ a - b := by
    rw [mul_one_div, div_le_iff₀ hct]; nlinarith [mul_pos ht0 hb]
  have hd1 : t * s * (1 / (b - t)) ≤ d - c := by
    rw [mul_one_div, div_le_iff₀ hbt]; nlinarith [mul_pos ht0 hc]
  have hk := mul_lt_mul_of_pos_left (key ht0 htb htc) (mul_pos ht0 hs)
  have hT : 0 < (1 + b) * (1 + c) := by positivity
  set T := (1 + b) * (1 + c) with hTd
  set L := 1 + b + c with hLd
  have hL0 : 0 < L := by positivity
  set H := 1 + a + s + d with hH
  have hH0 : 0 < H := by positivity
  have hsub := H_sub (a := a) (s := s) (d := d) hb.le hc.le
  rw [← hTd, ← hLd, ← hD, ← hH] at hsub
  have hJ : t * s * (b * c / T / t) = s * (b * c / T) := by field_simp
  -- `H - D L / T > 2 t s L / T`
  have hmain : 2 * r * (D * L / T) < (1 - r) * (H - D * L / T) := by
    have e : 2 * r * (D * L / T) = (1 - r) * (t * s * (2 * L / T)) := by
      have : 2 * r * (D * L / T) = 2 * (r * D) * (L / T) := by ring
      rw [this, htr]; ring
    rw [e]
    apply mul_lt_mul_of_pos_left _ hr1'
    rw [hsub]
    have : t * s * (1 / (c - t) + 1 / (b - t) + b * c / T / t) =
        t * s * (1 / (c - t)) + t * s * (1 / (b - t)) + t * s * (b * c / T / t) := by ring
    rw [this, hJ] at hk
    linarith
  have hrow := row_le hb.le hc.le hs.le hab hcd
  rw [← hTd, ← hLd, ← hD, ← hH] at hrow
  have hrow2 : D * (H * L - b * c) / T ≤ H * (D * L / T) := by
    have : H * (D * L / T) - D * (H * L - b * c) / T = D * (b * c) / T := by ring
    have h0 : 0 ≤ D * (b * c) / T := by positivity
    linarith
  have h1 : (1 + r) * (D * L / T) < (1 - r) * H := by linarith
  calc (1 + r) * (rowA a b c s + rowB b c s d) ≤ (1 + r) * (H * (D * L / T)) :=
        mul_le_mul_of_nonneg_left (hrow.trans hrow2) (by linarith)
    _ = H * ((1 + r) * (D * L / T)) := by ring
    _ < H * ((1 - r) * H) := mul_lt_mul_of_pos_left h1 hH0
    _ = (1 - r) * H ^ 2 := by ring

/-- The row bound without the cycle factor. -/
theorem row_path {a b c d s : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hab : b ≤ a) (hcd : c ≤ d) :
    rowA a b c s + rowB b c s d ≤ (1 + a + s + d) ^ 2 ∧
    (0 < b → 0 < c → rowA a b c s + rowB b c s d < (1 + a + s + d) ^ 2) := by
  have hrow := row_le hb hc hs hab hcd
  have hsub := H_sub (a := a) (s := s) (d := d) hb hc
  have hT : 0 < (1 + b) * (1 + c) := by positivity
  set T := (1 + b) * (1 + c) with hTd
  set D := T + s with hD
  have hD0 : 0 < D := by positivity
  set L := 1 + b + c with hLd
  set H := 1 + a + s + d with hH
  have hH0 : 0 < H := by rw [hH]; linarith
  have h0 : 0 ≤ H - D * L / T := by
    rw [hsub]
    have : 0 ≤ s * (b * c / T) := by positivity
    linarith
  have h1 : H ^ 2 - D * (H * L - b * c) / T = H * (H - D * L / T) + D * (b * c) / T := by
    field_simp; ring
  have h2 := mul_nonneg hH0.le h0
  constructor
  · have : 0 ≤ D * (b * c) / T := by positivity
    linarith
  · intro hb' hc'
    have : 0 < D * (b * c) / T := by positivity
    linarith

end Cyc
end DaviesKangOccupancy
