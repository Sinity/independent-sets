import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The scalar inequalities

The price is a step function. On each of 21 intervals of `c` the inequalities follow from finitely
many inequalities between rational numbers, which the kernel evaluates.
-/

noncomputable section

namespace FixedSize

section terms

variable {K : Type*} [Field K] [LinearOrder K]

/-- A direct payment from a hit of closed degree `x`. -/
def direct (t : K) (x : ℕ) : K := if 5 ≤ x then t / ((x : K) - 2) else 0

/-- Switched payments through a hit of closed degree `x` at a vertex of closed degree `s`. -/
def switched (t : K) (s x : ℕ) : K :=
  if 5 ≤ s then
    if x = 3 then t / ((s : K) - 1) else if x = 4 then 2 * t / ((s : K) - 2) else 0
  else 0

/-- Closed degrees for which a circuit payment is possible. -/
def CircuitType (s a b : ℕ) : Prop :=
  5 ≤ s ∧ 3 ≤ a ∧ 3 ≤ b ∧ a ≤ 5 ∧ b ≤ 5 ∧ (a = 5 ∨ b = 5 → 8 ≤ s)

instance (s a b : ℕ) : Decidable (CircuitType s a b) := by unfold CircuitType; infer_instance

def circuitCost (t : K) (s a b : ℕ) : K :=
  if CircuitType s a b then max (t / 2) (27 / 1200) else 0

/-- The denominator `d(x, z)` for a hit of closed degree `x` at a mark of closed degree `s`. -/
def den (s x : ℕ) : K := (x : K) - if s = 3 then 1 else 2

/-- The weight `2^(3-s)` of a mark of closed degree `s = 3, 4, 5`. -/
def markWeight (s : ℕ) : K := if s = 3 then 1 else if s = 4 then 1 / 2 else 1 / 4

/-- What a mark receives from its own set. -/
def markGain (t : K) (s a b : ℕ) : K := t * (markWeight s - 1 / den s a - 1 / den s b)

end terms

abbrev PrimType (s a b : ℕ) : Prop := s ≤ 4 ∧ 5 ≤ a ∧ 5 ≤ b
abbrev AuxType (s a b : ℕ) : Prop := s = 5 ∧ 8 ≤ a ∧ 8 ≤ b

/-- `(lo, hi, t, t')` in units of `1/100` and `1/1000`: on `lo ≤ c < hi` the price is `t` and the
price at `c - 1/10` is `t'`. -/
def cells : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 2, 150, 150), (2, 6, 150, 150), (6, 12, 150, 150), (12, 15, 150, 150),
   (15, 24, 135, 150), (24, 25, 135, 150), (25, 40, 135, 135), (40, 50, 115, 135),
   (50, 69, 115, 115), (69, 79, 95, 115), (79, 101, 95, 95), (101, 111, 70, 95),
   (111, 147, 70, 70), (147, 156, 70, 70), (156, 166, 50, 70), (166, 210, 50, 50),
   (210, 220, 30, 50), (220, 277, 30, 30), (277, 310, 30, 30), (310, 319, 0, 30),
   (319, 320, 0, 30)]

def rgain (q : ℕ × ℕ × ℕ × ℕ) (x : ℕ) : ℚ := 1 / ((q.2.1 : ℚ) / 100 + x)
def rloss (q : ℕ × ℕ × ℕ × ℕ) (s : ℕ) : ℚ := 1 / ((q.1 : ℚ) / 100 + s)
def rt (q : ℕ × ℕ × ℕ × ℕ) : ℚ := (q.2.2.1 : ℚ) / 1000
def rt' (q : ℕ × ℕ × ℕ × ℕ) : ℚ := (q.2.2.2 : ℚ) / 1000

def test2 (q : ℕ × ℕ × ℕ × ℕ) (s a b : ℕ) : Prop :=
  let h := rgain q a + rgain q b - rloss q s
  if PrimType s a b then 1 / 10000 ≤ h + markGain (rt q) s a b
  else if AuxType s a b then 1 / 10000 ≤ h + markGain (rt q) s a b ∧
    1 / 10000 ≤ h - max (direct (rt q) a) (direct (rt q) b)
  else 1 / 10000 ≤ h - direct (rt q) a - direct (rt q) b - switched (rt' q) s a
    - switched (rt' q) s b - circuitCost (rt' q) s a b

instance (q : ℕ × ℕ × ℕ × ℕ) (s a b : ℕ) : Decidable (test2 q s a b) := by
  unfold test2; infer_instance

def test3 (q : ℕ × ℕ × ℕ × ℕ) (x : ℕ) : Prop :=
  1 / 10000 ≤ rgain q x - direct (rt q) x ∧
    rloss q 4 + 2 / 10000 ≤ 3 * (rgain q x - direct (rt q) x)

instance (q : ℕ × ℕ × ℕ × ℕ) (x : ℕ) : Decidable (test3 q x) := by
  unfold test3; infer_instance

theorem all_test2 : ∀ q ∈ cells, ∀ s < 10, 3 ≤ s → ∀ a < 10, 2 ≤ a → ∀ b < 10, 2 ≤ b →
    test2 q s a b := by decide +kernel

theorem all_test3 : ∀ q ∈ cells, ∀ x < 10, 2 ≤ x → test3 q x := by decide +kernel

end FixedSize
