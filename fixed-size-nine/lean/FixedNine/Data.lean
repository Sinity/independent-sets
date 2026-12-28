import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Prices for closed degrees at most ten

Tables in units of `1 / 100000`, and the finite list of inequalities between them. All checks are
integer arithmetic in the kernel, in units of `1 / 252000000000`.
-/

namespace FixedSize.Nine

/-- Price of a selected vertex of closed degree `i` with `p` private neighbours: pair circuits. -/
def tq (i p : ℕ) : ℕ := (match i with
  | 4 => [1875]
  | 5 => [8333, 4688]
  | 6 => [11979, 7206, 1838, 1225]
  | 7 => [14357, 11769, 9156, 6477, 3538]
  | 8 => [16190, 12923, 9546, 5926, 3624]
  | 9 => [18992, 13579, 9393, 4946, 1116]
  | 10 => [21429, 14274, 9711, 4958, 2077]
  | _ => []).getD p 0

/-- The same for triple circuits. -/
def tt (i p : ℕ) : ℕ := (match i with
  | 8 => [893, 728, 452]
  | 9 => [2532, 2078, 1688, 1038, 160]
  | 10 => [3750, 3128, 2730, 2135, 1710, 1270, 1429, 1905]
  | _ => []).getD p 0

def trRow : ℕ → List ℕ
  | 4 => [1250]
  | 5 => [3125]
  | 6 => [4179, 613]
  | 7 => [2549, 966]
  | 8 => [3102, 1354, 162]
  | 9 => [3797, 2253, 740]
  | 10 => [4158, 2955, 1238, 134]
  | _ => []

/-- Payment for an exchange of two vertices at a label of closed degree `j`. -/
def tr (i j : ℕ) : ℕ := if 3 ≤ j then (trRow i).getD (j - 3) 0 else 0

/-- Row maxima. -/
def bq : ℕ → ℕ
  | 4 => 1875 | 5 => 8333 | 6 => 11979 | 7 => 14357 | 8 => 16190 | 9 => 18992 | 10 => 21429
  | _ => 0

def bt : ℕ → ℕ
  | 8 => 893 | 9 => 2532 | 10 => 3750
  | _ => 0

/-- Smallest closed degree of the two hits of a pair label. -/
def mm : ℕ → ℕ
  | 3 => 4 | 4 => 6 | 5 => 7 | 6 => 7
  | _ => 100

/-- `⌊1000 / √d⌋` for the products that occur. -/
def rt : ℕ → ℕ
  | 1 => 1000 | 2 => 707 | 3 => 577 | 4 => 500 | 6 => 408 | 8 => 353 | 9 => 333 | 12 => 288
  | 16 => 250
  | _ => 0

/-- Weight of a pair label in units of `1 / 1000`. -/
def wt (j U d : ℕ) : ℕ := if j = 5 ∧ U = 0 then 270 else min (1000 / 2 ^ (j - 3 - U)) (rt d)

/-- Reserve at zero per unit of excess. -/
def ord : ℕ → ℕ
  | 8 => 1900 | 9 => 3200 | 10 => 4400
  | _ => 118

/-- Reserve at a double hit with a hit of smaller degree. -/
def flg : ℕ → ℕ
  | 3 => 10500 | 4 => 14100 | 5 => 11500 | 6 => 8400 | 7 => 6300 | 8 => 6500 | 9 => 6100
  | _ => 5500

/-! ### Integer form -/

def beta (i : ℕ) : ℤ := if i = 2 then 92400000000 else 252000000000 / (i : ℤ)
def hit (i p : ℕ) : ℤ := beta i - (((tq i p + tt i p) * 2520000 / (i - 1 - p) : ℕ) : ℤ)
def recv (s i : ℕ) : ℤ := 2777040 * (((i - 2) * tr s i : ℕ) : ℤ)
def circB (s i l : ℕ) : ℤ :=
  if (3 ≤ i ∧ i ≤ 6 ∧ mm i ≤ s) ∧ (3 ≤ l ∧ l ≤ 6 ∧ mm l ≤ s) then 1388520 * (bq s : ℤ) else 0
def circD (s i l : ℕ) : ℤ := if i = 4 ∧ l = 4 ∧ 6 ≤ s then 1388520 * (bt s : ℤ) else 0

/-- Everything at a double hit except the income of a label. -/
def base (s i p l t : ℕ) : ℤ :=
  hit i p + hit l t - beta s - recv s i - recv s l - circB s i l - circD s i l

def lab (s i p l t u v : ℕ) : ℤ := base s i p l t +
  2520000 * (((p - u) * tr i s + (t - v) * tr l s : ℕ) : ℤ)

/-- Test at a double hit. -/
def okPair (s i p l t : ℕ) : Bool :=
  if i < s ∨ l < s then decide (2520000 * (flg s : ℤ) ≤ base s i p l t)
  else if mm s ≤ i ∧ mm s ≤ l then
    ((List.range (p + 1)).all fun u => (List.range (t + 1)).all fun v =>
      if u + v ≤ s - 3 then
        decide (2520000 * (ord s : ℤ) ≤ lab s i p l t u v +
          2520 * ((min (tq i p) (tq l t) * wt s (u + v) ((s - 2 - u) * (s - 2 - v)) : ℕ) : ℤ))
      else true) &&
    (s ≠ 4 || decide (2520000 * (ord s : ℤ) + 2520000 * 1200 ≤ lab s i p l t 0 0 +
      2520000 * ((min (tq i p) (tq l t) : ℕ) : ℤ)))
  else decide (2520000 * (ord s : ℤ) ≤ base s i p l t)

theorem pair_check : ((List.range 8).all fun s => (List.range 9).all fun i =>
    (List.range (i + 1)).all fun p => (List.range 9).all fun l => (List.range (l + 1)).all fun t =>
      okPair (s + 3) (i + 2) p (l + 2) t) = true := by decide +kernel

theorem okPair_true {s i p l t : ℕ} (hs : 3 ≤ s) (hs' : s ≤ 10) (hi : 2 ≤ i) (hi' : i ≤ 10)
    (hp : p + 2 ≤ i) (hl : 2 ≤ l) (hl' : l ≤ 10) (ht : t + 2 ≤ l) : okPair s i p l t = true := by
  have h := pair_check
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (s - 3) (by omega) (i - 2) (by omega) p (by omega) (l - 2) (by omega) t (by omega)
  rwa [Nat.sub_add_cancel hs, Nat.sub_add_cancel hi, Nat.sub_add_cancel hl] at this

def okTrip (i p l t m u : ℕ) : Bool :=
  decide (2520000 * 236 ≤ hit i p + hit l t + hit m u - beta 4 +
    2520000 * ((min (tt i p) (min (tt l t) (tt m u)) +
      1200 * ((if p = 8 then 1 else 0) + (if t = 8 then 1 else 0) + if u = 8 then 1 else 0) : ℕ) : ℤ))

theorem trip_check : ((List.range 5).all fun i => (List.range (i + 5)).all fun p =>
    (List.range 5).all fun l => (List.range (l + 5)).all fun t =>
    (List.range 5).all fun m => (List.range (m + 5)).all fun u =>
      okTrip (i + 6) p (l + 6) t (m + 6) u) = true := by decide +kernel

theorem okTrip_true {i p l t m u : ℕ} (hi : 6 ≤ i) (hi' : i ≤ 10) (hp : p + 2 ≤ i)
    (hl : 6 ≤ l) (hl' : l ≤ 10) (ht : t + 2 ≤ l) (hm : 6 ≤ m) (hm' : m ≤ 10) (hu : u + 2 ≤ m) :
    okTrip i p l t m u = true := by
  have h := trip_check
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (i - 6) (by omega) p (by omega) (l - 6) (by omega) t (by omega) (m - 6) (by omega) u
    (by omega)
  rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hl, Nat.sub_add_cancel hm] at this

/-- One hit in general, one hit of closed degree at most five, one of closed degree four. -/
theorem hit_check : ((List.range 9).all fun i => (List.range (i + 1)).all fun p =>
    decide (2520000 * 7202 ≤ hit (i + 2) p) &&
    (3 < i || decide (2520000 * 17000 ≤ hit (i + 2) p)) &&
    (i ≠ 2 || decide (2520000 * 24375 ≤ hit (i + 2) p))) = true := by decide +kernel

theorem hit_low {i p : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 10) (hp : p + 2 ≤ i) :
    2520000 * 7202 ≤ hit i p ∧ (i ≤ 5 → 2520000 * 17000 ≤ hit i p) ∧
      (i = 4 → 2520000 * 24375 ≤ hit i p) := by
  have h := hit_check
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  have := h (i - 2) (by omega) p (by omega)
  rw [Nat.sub_add_cancel hi] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  exact ⟨h1, fun h => h2.resolve_left (by omega), fun h => h3.resolve_left (by omega)⟩

/-- Weights of pair labels. -/
theorem wt_check : ∀ j ∈ Finset.Icc 3 6, ∀ u ∈ Finset.range 4, ∀ v ∈ Finset.range 4,
    u + v ≤ j - 3 →
    wt j (u + v) ((j - 2 - u) * (j - 2 - v)) ^ 2 * ((j - 2 - u) * (j - 2 - v)) ≤ 1000000 ∧
    (u + v + 1 ≤ j - 3 →
      2 * wt j (u + v) ((j - 2 - u) * (j - 2 - v)) ^ 2 * ((j - 3 - u) * (j - 3 - v)) ≤ 1000000) ∧
    ∀ k ∈ Finset.range 4, u + v + k ≤ j - 3 → ¬ (j = 5 ∧ k = 2) →
      wt j (u + v) ((j - 2 - u) * (j - 2 - v)) * 2 ^ k ≤ 1000 := by decide +kernel

theorem table_bounds : ∀ i ∈ Finset.range 11, ∀ p ∈ Finset.range 11,
    tq i p ≤ bq i ∧ tt i p ≤ bt i ∧ bq i ≤ 21429 ∧ bt i ≤ 3750 := by decide +kernel

theorem private_zero : ∀ i ∈ Finset.range 11, tq i (i - 1) = 0 ∧ tt i (i - 1) = 0 := by decide

theorem bt_zero : ∀ i ∈ Finset.range 6, bt i = 0 := by decide

/-! ### Real form -/

noncomputable section

/-- `1 / i`, except for closed degree two. -/
def betaR (i : ℕ) : ℝ := if i = 2 then 11 / 30 else 1 / i

theorem beta_cast {i : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 10) :
    ((beta i : ℤ) : ℝ) = 252000000000 * betaR i := by
  interval_cases i <;> norm_num [beta, betaR]

theorem hit_cast {i p : ℕ} (hi : 2 ≤ i) (hi' : i ≤ 10) (hp : p + 2 ≤ i) :
    ((hit i p : ℤ) : ℝ) =
      252000000000 * (betaR i - ((tq i p + tt i p : ℕ) : ℝ) / 100000 / ((i : ℝ) - 1 - p)) := by
  unfold hit
  rw [Int.cast_sub, beta_cast hi hi']
  have : p ≤ 8 := by omega
  interval_cases i <;> interval_cases p <;> first | omega | (norm_num [tq, tt]; done) | (norm_num [tq, tt]; ring)

end

end FixedSize.Nine
