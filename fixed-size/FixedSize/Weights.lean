import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insertion weights for two classes of vertices

The benchmark has `m` cliques of order `a` and `n` cliques of order `b`, where `a < b ≤ 2 a`. An
independent `k`-set with `h` vertices of the larger closed degree gives the weight `U h` to
available vertices of that kind and `V h` to the others. `exists_weights` constructs `U` and `V`.
-/

open Finset

noncomputable section

namespace FixedSize.TwoClass

/-- A discrete maximum principle. -/
theorem max_principle {e P Q C : ℕ → ℝ} {L R : ℕ}
    (hP : ∀ h, L ≤ h → h < R → 0 ≤ P h) (hQ : ∀ h, L ≤ h → h < R → 0 ≤ Q h)
    (hPR : ∀ h, h + 1 = R → P h = 0) (hQL : Q L = 0) (hC : ∀ h, L ≤ h → h < R → 0 < C h)
    (h : ∀ h, L ≤ h → h < R → C h * e h ≤ P h * (e (h + 1) - e h) - Q h * (e h - e (h - 1))) :
    ∀ h, L ≤ h → h < R → e h ≤ 0 := by
  intro i hi hi'
  obtain ⟨j, hj, hmax⟩ := exists_max_image (Ico L R) e ⟨i, mem_Ico.2 ⟨hi, hi'⟩⟩
  obtain ⟨h1, h2⟩ := mem_Ico.1 hj
  refine (hmax i (mem_Ico.2 ⟨hi, hi'⟩)).trans ?_
  by_contra hpos
  push Not at hpos
  have a1 : P j * (e (j + 1) - e j) ≤ 0 := by
    by_cases hR : j + 1 = R
    · rw [hPR j hR, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hP j h1 h2)
        (sub_nonpos.2 (hmax _ (mem_Ico.2 ⟨by omega, by omega⟩)))
  have a2 : 0 ≤ Q j * (e j - e (j - 1)) := by
    by_cases hL : j = L
    · rw [hL, hQL, zero_mul]
    · exact mul_nonneg (hQ j h1 h2) (sub_nonneg.2 (hmax _ (mem_Ico.2 ⟨by omega, by omega⟩)))
  have a3 := mul_pos (hC j h1 h2) hpos
  have := h j h1 h2
  linarith

/-- Parameters. `x = (b - a) / a`. -/
structure Par where
  (a b x : ℝ)
  (m n k : ℕ)
  ha : 0 < a
  hx : 0 < x
  hx1 : x ≤ 1
  hb : b = a * (1 + x)
  hm : 0 < m
  hn : 0 < n
  hk : 0 < k
  hkN : k < m + n

namespace Par

variable (p : Par)

def N : ℝ := p.m + p.n
def d : ℝ := p.a * p.x
def P (h : ℕ) : ℝ := p.b * ((p.k : ℝ) - h) * ((p.n : ℝ) - h)
def Q (h : ℕ) : ℝ := p.a * h * ((p.m : ℝ) - p.k + h)
/-- The support of the benchmark is `[L, R]`. -/
def L : ℕ := p.k - p.m
def R : ℕ := min p.n p.k
def S : ℝ := p.x ^ 2 / ((p.N + p.x) * (p.N - 1))

theorem hLR : p.L < p.R := by
  have := p.hm; have := p.hn; have := p.hk; have := p.hkN
  unfold L R; omega

theorem hkN' : (p.k : ℝ) + 1 ≤ p.N := by
  have := p.hkN; unfold N; exact_mod_cast this

theorem k1 : (1 : ℝ) ≤ p.k := by exact_mod_cast p.hk

theorem N2 : (2 : ℝ) ≤ p.N := by have := p.hkN'; have := p.k1; linarith

theorem d_pos : 0 < p.d := mul_pos p.ha p.hx

theorem b_pos : 0 < p.b := by rw [p.hb]; have := p.ha; have := p.hx; positivity

theorem S_nonneg : 0 ≤ p.S := by
  have := p.N2; have := p.hx
  exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))

theorem Q_L : p.Q p.L = 0 := by
  unfold Q L
  rcases Nat.le_total p.k p.m with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  · rw [Nat.cast_sub h]; ring

theorem P_R : p.P p.R = 0 := by
  unfold P R
  rcases Nat.le_total p.n p.k with h | h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right h]; ring

theorem le_R {h : ℕ} (hh : h ≤ p.R) : (h : ℝ) ≤ p.n ∧ (h : ℝ) ≤ p.k := by
  have := le_min_iff.1 hh
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem L_le {h : ℕ} (hh : p.L ≤ h) : (p.k : ℝ) ≤ p.m + h := by
  have : p.k ≤ p.m + h := by unfold L at hh; omega
  exact_mod_cast this

theorem P_nonneg {h : ℕ} (hh : h ≤ p.R) : 0 ≤ p.P h := by
  obtain ⟨h1, h2⟩ := p.le_R hh
  exact mul_nonneg (mul_nonneg p.b_pos.le (by linarith)) (by linarith)

theorem P_pos {h : ℕ} (hh : h < p.R) : 0 < p.P h := by
  obtain ⟨h1, h2⟩ := p.le_R (Nat.succ_le_of_lt hh)
  push_cast at h1 h2
  exact mul_pos (mul_pos p.b_pos (by linarith)) (by linarith)

theorem Q_nonneg {h : ℕ} (hh : p.L ≤ h) : 0 ≤ p.Q h := by
  have := p.L_le hh
  exact mul_nonneg (mul_nonneg p.ha.le (Nat.cast_nonneg _)) (by linarith)

/-- The coefficient in the difference equation. -/
def Dc (h : ℕ) : ℝ := p.a * p.N + p.d * ((p.n : ℝ) + p.k - 2 * h - 1)

theorem Dc_pos {h : ℕ} (hh : h < p.R) : 0 < p.Dc h := by
  obtain ⟨h1, h2⟩ := p.le_R (Nat.succ_le_of_lt hh)
  push_cast at h1 h2
  have := p.N2
  have a1 : 0 < p.a * p.N := mul_pos p.ha (by linarith)
  have a2 : 0 ≤ p.d * ((p.n : ℝ) + p.k - 2 * h - 1) := mul_nonneg p.d_pos.le (by linarith)
  unfold Dc; linarith

/-- The upper bound for the edge values. -/
def f (h : ℕ) : ℝ := p.x / (p.N + p.x * ((p.k : ℝ) - h))

variable {p}

/-- The equations on the support. -/
def Eqn (g : ℕ → ℝ) (μ : ℝ) : Prop :=
  ∀ h, p.L ≤ h → h ≤ p.R → p.P h * g h - p.Q h * g (h - 1) = p.d * (μ - h)

theorem first {g : ℕ → ℝ} {μ : ℝ} (e : Eqn (p := p) g μ) {h : ℕ} (h1 : p.L ≤ h) (h2 : h < p.R) :
    p.Dc h * g h - p.P (h + 1) * (g (h + 1) - g h) + p.Q h * (g h - g (h - 1)) = p.d := by
  have a1 := e h h1 h2.le
  have a2 := e (h + 1) (by omega) h2
  rw [Nat.add_sub_cancel] at a2
  have : p.Dc h = p.P h - p.P (h + 1) + p.Q (h + 1) - p.Q h := by
    unfold Dc P Q N d; rw [p.hb]; push_cast; ring
  rw [this]
  push_cast at a2
  linear_combination a1 - a2

theorem f_den {h : ℕ} (hh : h ≤ p.k) : 0 < p.N + p.x * ((p.k : ℝ) - h) := by
  have : (h : ℝ) ≤ p.k := by exact_mod_cast hh
  have := p.N2
  have := mul_nonneg p.hx.le (by linarith : 0 ≤ (p.k : ℝ) - h)
  linarith

theorem f_step {h : ℕ} (hh : h + 1 ≤ p.k) : 0 ≤ p.f (h + 1) - p.f h := by
  have h1 := f_den (p := p) hh
  have h2 := f_den (p := p) (h := h) (by omega)
  push_cast at h1
  have := p.hx
  unfold f
  rw [sub_nonneg]
  push_cast
  exact div_le_div_of_nonneg_left this.le h1 (by linarith)

theorem le_f {g : ℕ → ℝ} {μ : ℝ} (e : Eqn (p := p) g μ) :
    ∀ h, p.L ≤ h → h < p.R → g h ≤ p.f h := by
  have := max_principle (e := fun h => g h - p.f h) (P := fun h => p.P (h + 1)) (Q := p.Q)
    (C := p.Dc) (L := p.L) (R := p.R) (fun h _ h2 => p.P_nonneg h2) (fun h h1 _ => p.Q_nonneg h1)
    (fun h hR => by rw [hR]; exact p.P_R) p.Q_L (fun h _ h2 => p.Dc_pos h2) ?_
  · intro h h1 h2; have := this h h1 h2; linarith
  intro h h1 h2
  have a := first e h1 h2
  obtain ⟨r1, r2⟩ := p.le_R (Nat.succ_le_of_lt h2)
  have hk : h + 1 ≤ p.k := (le_min_iff.1 (Nat.succ_le_of_lt h2)).2
  have q : 0 ≤ p.Q h * (p.f h - p.f (h - 1)) := by
    refine mul_nonneg (p.Q_nonneg h1) ?_
    rcases h with _ | h
    · simp
    · exact f_step (by omega)
  have b : p.d ≤ p.Dc h * p.f h - p.P (h + 1) * (p.f (h + 1) - p.f h) := by
    have X := f_den (p := p) (h := h) (by omega)
    have Y := f_den (p := p) hk
    have hN := p.hkN'
    push_cast at Y r1 r2
    have e1 : p.Dc h * p.f h - p.P (h + 1) * (p.f (h + 1) - p.f h) - p.d =
        p.a * p.x ^ 2 * ((p.n : ℝ) - h - 1) * (p.N - (p.k - h - 1)) /
          ((p.N + p.x * ((p.k : ℝ) - h)) * (p.N + p.x * ((p.k : ℝ) - (h + 1)))) := by
      unfold Dc f P d; rw [p.hb]; push_cast
      have := X.ne'; have := Y.ne'
      field_simp
      ring
    have e2 : 0 ≤ p.a * p.x ^ 2 * ((p.n : ℝ) - h - 1) * (p.N - (p.k - h - 1)) /
          ((p.N + p.x * ((p.k : ℝ) - h)) * (p.N + p.x * ((p.k : ℝ) - (h + 1)))) := by
      have := p.ha
      have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      refine div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
        (mul_pos X Y).le
    linarith
  linarith

/-- The largest slope. -/
def σ (p : Par) (g : ℕ → ℝ) : ℝ := p.x * g (p.R - 1) / (p.N - 1)

theorem slopes {g : ℕ → ℝ} {μ : ℝ} (e : Eqn (p := p) g μ) (h0 : ∀ h, p.L ≤ h → h < p.R → 0 ≤ g h) :
    ∀ h, p.L ≤ h → h + 1 < p.R → 0 ≤ g (h + 1) - g h ∧ g (h + 1) - g h ≤ p.σ g := by
  have hN := p.N2
  have hd := p.d_pos
  set z : ℕ → ℝ := fun h => g (h + 1) - g h with hz
  set C : ℕ → ℝ := fun h => 2 * (p.a * (p.N - 1) + p.d * ((p.n : ℝ) + p.k - 2 * h - 3)) with hC
  have second (h : ℕ) (h1 : p.L ≤ h) (h2 : h + 1 < p.R) :
      C h * z h = p.P (h + 2) * (z (h + 1) - z h) - p.Q h * (z h - z (h - 1)) + 2 * p.d * g h := by
    have a1 := first e h1 (by omega : h < p.R)
    have a2 := first e (by omega : p.L ≤ h + 1) h2
    rw [Nat.add_sub_cancel] at a2
    have c : p.Q h * z (h - 1) = p.Q h * (g h - g (h - 1)) := by
      rcases h with _ | h
      · simp [Q]
      · simp [hz]
    have e1 : C h = p.Dc (h + 1) + p.P (h + 1) - p.P (h + 2) + p.Q (h + 1) - p.Q h := by
      simp only [hC]; unfold Dc P Q N d; rw [p.hb]; push_cast; ring
    have e2 : p.Dc (h + 1) = p.Dc h - 2 * p.d := by unfold Dc; push_cast; ring
    rw [mul_sub (p.Q h), c, e1]
    simp only [hz]
    linear_combination a2 - a1 - (g h) * e2
  have Cpos (h : ℕ) (h2 : h < p.R - 1) : 0 < C h := by
    obtain ⟨r1, r2⟩ := p.le_R (by omega : h + 2 ≤ p.R)
    push_cast at r1 r2
    have a1 : 0 < p.a * (p.N - 1) := mul_pos p.ha (by linarith)
    have a2 : 0 ≤ p.d * ((p.n : ℝ) + p.k - 2 * h - 3) := mul_nonneg hd.le (by linarith)
    simp only [hC]; linarith
  have PR (h : ℕ) (hh : h + 1 = p.R - 1) : p.P (h + 2) = 0 := by
    rw [show h + 2 = p.R by omega]; exact p.P_R
  have lower : ∀ h, p.L ≤ h → h < p.R - 1 → -z h ≤ 0 := by
    refine max_principle (P := fun h => p.P (h + 2)) (Q := p.Q) (C := C)
      (fun h _ h2 => p.P_nonneg (by omega)) (fun h h1 _ => p.Q_nonneg h1) PR p.Q_L
      (fun h _ h2 => Cpos h h2) fun h h1 h2 => ?_
    have a := second h h1 (by omega)
    have b := mul_nonneg hd.le (h0 h h1 (by omega))
    linarith
  have mono : ∀ i h, p.L ≤ h → h + i = p.R - 1 → g h ≤ g (p.R - 1) := by
    intro i
    induction i with
    | zero => intro h _ hh; rw [← hh]; exact le_rfl
    | succ i ih =>
      intro h h1 hh
      have := lower h h1 (by omega)
      have := ih (h + 1) (by omega) (by omega)
      simp only [hz] at *
      linarith
  have upper : ∀ h, p.L ≤ h → h < p.R - 1 → z h - p.σ g ≤ 0 := by
    refine max_principle (P := fun h => p.P (h + 2)) (Q := p.Q) (C := C)
      (fun h _ h2 => p.P_nonneg (by omega)) (fun h h1 _ => p.Q_nonneg h1) PR p.Q_L
      (fun h _ h2 => Cpos h h2) fun h h1 h2 => ?_
    have a := second h h1 (by omega)
    have b := mono (p.R - 1 - h) h h1 (by omega)
    obtain ⟨r1, r2⟩ := p.le_R (by omega : h + 2 ≤ p.R)
    push_cast at r1 r2
    have gR := h0 (p.R - 1) (by omega) (by omega)
    have s0 : 0 ≤ p.σ g := div_nonneg (mul_nonneg p.hx.le gR) (by linarith)
    have s1 : p.a * (p.N - 1) * p.σ g = p.d * g (p.R - 1) := by
      unfold σ d
      have : p.N - 1 ≠ 0 := by linarith
      field_simp
    have s2 : 0 ≤ p.d * ((p.n : ℝ) + p.k - 2 * h - 3) * p.σ g :=
      mul_nonneg (mul_nonneg hd.le (by linarith)) s0
    have s3 := mul_le_mul_of_nonneg_left b hd.le
    have s4 : C h * p.σ g = 2 * (p.d * g (p.R - 1)) +
        2 * (p.d * ((p.n : ℝ) + p.k - 2 * h - 3) * p.σ g) := by
      simp only [hC]; linear_combination 2 * s1
    linarith
  intro h h1 h2
  exact ⟨by have := lower h h1 (by omega); simp only [hz] at this; linarith,
    by have := upper h h1 (by omega); simp only [hz] at this; linarith⟩

/-! ### Extension to all levels -/

/-- Linear continuation on both sides of the support. -/
def ext (p : Par) (g : ℕ → ℝ) (h : ℕ) : ℝ :=
  if h < p.L then g p.L - ((p.L : ℝ) - h) * p.S
  else if h < p.R then g h else g (p.R - 1) + ((h : ℝ) - p.R + 1) * p.σ g

/-- The properties of the extended values. -/
structure Good (p : Par) (g : ℕ → ℝ) (μ : ℝ) : Prop where
  nonneg : ∀ h < p.k, 0 ≤ g h
  mono : ∀ h, h + 1 < p.k → 0 ≤ g (h + 1) - g h
  slope : ∀ h, h + 1 < p.k → g (h + 1) - g h ≤ p.S
  drift : ∀ h ≤ p.k, p.P h * g h - p.Q h * g (h - 1) ≤ p.d * (μ - h)
  le_f : ∀ h < p.R, g h ≤ p.f h
  le_N : ∀ h < p.k, g h ≤ p.x / p.N
  top : p.R = p.n → -p.Q p.n * g (p.n - 1) = p.d * (μ - p.n)
  right : ∀ h, p.R ≤ h → g h - g (h - 1) = p.x * g (p.R - 1) / (p.N - 1)

set_option maxHeartbeats 1600000 in
-- One long case analysis over the three ranges of levels.
theorem extend {g : ℕ → ℝ} {μ : ℝ} (e : Eqn (p := p) g μ)
    (h0 : ∀ h, p.L ≤ h → h < p.R → 0 ≤ g h) : Good p (p.ext g) μ := by
  have hLR := p.hLR
  have hN := p.N2
  have hkN := p.hkN'
  have hx := p.hx
  have hx1 := p.hx1
  have ha := p.ha
  have hd := p.d_pos
  have hS := p.S_nonneg
  have hRk : p.R ≤ p.k := min_le_right _ _
  have F := le_f e
  have Z := slopes e h0
  set gL := g p.L with hgL
  set gR := g (p.R - 1) with hgR
  have gR0 : 0 ≤ gR := h0 _ (by omega) (by omega)
  have gL0 : 0 ≤ gL := h0 _ le_rfl hLR
  have σ0 : 0 ≤ p.σ g := div_nonneg (mul_nonneg hx.le gR0) (by linarith)
  have small (h : ℕ) (hh : h < p.R) : p.f h ≤ p.x / (p.N + p.x) := by
    have : ((h + 1 : ℕ) : ℝ) ≤ p.k := (p.le_R (Nat.succ_le_of_lt hh)).2
    push_cast at this
    exact div_le_div_of_nonneg_left hx.le (by linarith) (by nlinarith)
  have eS : p.a * (p.N - 1) * p.S = p.d * (p.x / (p.N + p.x)) := by
    unfold S d
    have : p.N - 1 ≠ 0 := by linarith
    have : p.N + p.x ≠ 0 := by linarith
    field_simp
  have eσ : p.a * (p.N - 1) * p.σ g = p.d * gR := by
    unfold σ d
    have : p.N - 1 ≠ 0 := by linarith
    field_simp
    rfl
  have σS : p.σ g ≤ p.S := by
    have p0 : 0 < p.a * (p.N - 1) := mul_pos ha (by linarith)
    refine le_of_mul_le_mul_left ?_ p0
    rw [eσ, eS]
    exact mul_le_mul_of_nonneg_left ((F _ (by omega) (by omega)).trans (small _ (by omega))) hd.le
  -- values
  have vL (h : ℕ) (hh : h < p.L) : p.ext g h = gL - ((p.L : ℝ) - h) * p.S := ite_eq_left hh
  have vM (h : ℕ) (h1 : p.L ≤ h) (h2 : h < p.R) : p.ext g h = g h := by
    rw [ext, ite_eq_right (by omega), ite_eq_left h2]
  have vR (h : ℕ) (h1 : p.R ≤ h) : p.ext g h = gR + ((h : ℝ) - p.R + 1) * p.σ g := by
    rw [ext, ite_eq_right (by omega), ite_eq_right (by omega)]
  have vL' (h : ℕ) (hh : h ≤ p.L) : p.ext g h = gL - ((p.L : ℝ) - h) * p.S := by
    rcases hh.lt_or_eq with h1 | h1
    · exact vL h h1
    · rw [h1, vM _ le_rfl hLR]; ring
  have vR' (h : ℕ) (h1 : p.R ≤ h + 1) : p.ext g h = gR + ((h : ℝ) - p.R + 1) * p.σ g := by
    rcases Nat.lt_or_ge h p.R with h2 | h2
    · have h3 : h = p.R - 1 := by omega
      have h4 : (h : ℝ) + 1 = p.R := by exact_mod_cast (by omega : h + 1 = p.R)
      rw [vM h (by omega) h2, h3, ← hgR, ← h3]
      rw [show (h : ℝ) - p.R + 1 = 0 by linarith]; ring
    · exact vR h h2
  -- increments
  have inc (h : ℕ) : 0 ≤ p.ext g (h + 1) - p.ext g h ∧ p.ext g (h + 1) - p.ext g h ≤ p.S := by
    by_cases h1 : h < p.L
    · rw [vL' (h + 1) h1, vL' h h1.le]
      push_cast
      constructor <;> linarith
    · by_cases h2 : h + 1 < p.R
      · rw [vM _ (by omega) h2, vM _ (by omega) (by omega)]
        have := Z h (by omega) h2
        exact ⟨this.1, this.2.trans σS⟩
      · rw [vR' (h + 1) (by omega), vR' h (by omega)]
        push_cast
        constructor <;> linarith
  -- positivity on the left
  have gLS : (p.L : ℝ) * p.S ≤ gL := by
    rcases Nat.eq_zero_or_pos p.L with hL | hL
    · rw [hL]; simpa using gL0
    have hLk : (p.k : ℝ) = p.m + p.L := by
      have : p.k = p.m + p.L := by unfold L at hL ⊢; omega
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ p.m := by exact_mod_cast p.hm
    have a1 := first e le_rfl hLR
    rw [p.Q_L, zero_mul, add_zero] at a1
    have a2 : 0 ≤ p.P (p.L + 1) * (g (p.L + 1) - g p.L) := by
      by_cases h2 : p.L + 1 < p.R
      · exact mul_nonneg (p.P_nonneg h2.le) (Z _ le_rfl h2).1
      · rw [show p.L + 1 = p.R by omega, p.P_R, zero_mul]
    have a3 : p.d ≤ p.Dc p.L * gL := by linarith
    have eD : p.Dc p.L = p.a * (p.N + p.x * (p.N - p.L - 1)) := by
      unfold Dc d N; rw [hLk]; ring
    have l0 : (0 : ℝ) ≤ p.L := Nat.cast_nonneg _
    have l1 : (p.L : ℝ) ≤ p.N - 2 := by unfold N at hkN ⊢; linarith
    have q0 : 0 < p.N + p.x * (p.N - p.L - 1) := by nlinarith
    have a4 : p.x ≤ (p.N + p.x * (p.N - p.L - 1)) * gL := by
      rw [eD] at a3
      unfold d at a3
      have : p.a * p.x ≤ p.a * ((p.N + p.x * (p.N - p.L - 1)) * gL) := by linarith
      exact le_of_mul_le_mul_left this ha
    refine le_of_mul_le_mul_left ?_ q0
    refine le_trans ?_ a4
    unfold S
    have den : 0 < (p.N + p.x) * (p.N - 1) := mul_pos (by linarith) (by linarith)
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ den]
    have key : p.x * (p.L * (p.N + p.x * (p.N - p.L - 1))) ≤ (p.N + p.x) * (p.N - 1) := by
      have b1 : p.x * (p.L * (p.N - p.L - 1)) ≤ p.N * (p.N - p.L - 1) := by
        have : p.x * p.L ≤ p.N := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ p.N - p.L - 1)]
      have b2 : p.L * (p.N + p.x * (p.N - p.L - 1)) ≤ p.N * (p.N - 1) := by linarith
      have b3 : 0 ≤ p.L * (p.N + p.x * (p.N - p.L - 1)) := mul_nonneg l0 q0.le
      nlinarith [mul_le_mul_of_nonneg_right hx1 b3]
    nlinarith [mul_le_mul_of_nonneg_left key hx.le]
  have nn (h : ℕ) : 0 ≤ p.ext g h := by
    by_cases h1 : h < p.L
    · rw [vL h h1]
      have : 0 ≤ (h : ℝ) * p.S := mul_nonneg (Nat.cast_nonneg _) hS
      linarith
    · by_cases h2 : h < p.R
      · rw [vM h (by omega) h2]; exact h0 h (by omega) h2
      · rw [vR h (by omega)]
        have : (p.R : ℝ) ≤ h := by exact_mod_cast (by omega : p.R ≤ h)
        have := mul_nonneg (by linarith : 0 ≤ (h : ℝ) - p.R + 1) σ0
        linarith
  -- the upper bound on the left
  have fS (h : ℕ) (hh : h + 2 ≤ p.k) : p.f (h + 1) - p.f h ≤ p.S := by
    have X := f_den (p := p) (h := h) (by omega)
    have Y := f_den (p := p) (h := h + 1) (by omega)
    have hh' : ((h + 2 : ℕ) : ℝ) ≤ p.k := by exact_mod_cast hh
    push_cast at Y hh'
    have e1 : p.f (h + 1) - p.f h = p.x ^ 2 /
        ((p.N + p.x * ((p.k : ℝ) - h)) * (p.N + p.x * ((p.k : ℝ) - (h + 1)))) := by
      unfold f; push_cast
      have := X.ne'; have := Y.ne'
      field_simp; ring
    rw [e1]
    unfold S
    refine div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) (by linarith)) ?_
    exact mul_le_mul (by nlinarith) (by nlinarith) (by linarith) X.le
  have fL : ∀ t h, h + t = p.L → p.ext g h ≤ p.f h := by
    intro t
    induction t with
    | zero => intro h hh; rw [show h = p.L by omega, vM _ le_rfl hLR]; exact F _ le_rfl hLR
    | succ t ih =>
      intro h hh
      have a1 := ih (h + 1) (by omega)
      have a2 := fS h (by omega)
      rw [vL' (h + 1) (by omega)] at a1
      rw [vL' h (by omega)]
      push_cast at a1
      linarith
  have lf (h : ℕ) (hh : h < p.R) : p.ext g h ≤ p.f h := by
    by_cases h1 : h < p.L
    · exact fL (p.L - h) h (by omega)
    · rw [vM h (by omega) hh]; exact F h (by omega) hh
  refine ⟨fun h _ => nn h, fun h _ => (inc h).1, fun h _ => (inc h).2, ?_, lf, ?_, ?_, ?_⟩
  · -- the inequality for all levels
    intro h hk
    by_cases h1 : h < p.L
    · -- left
      have hLk : (p.k : ℝ) = p.m + p.L := by
        have : p.k = p.m + p.L := by unfold L at h1 ⊢; omega
        exact_mod_cast this
      have a1 := first e le_rfl hLR
      rw [p.Q_L, zero_mul, add_zero] at a1
      have a2 : p.P (p.L + 1) * (g (p.L + 1) - g p.L) ≤ p.P (p.L + 1) * p.S := by
        by_cases h2 : p.L + 1 < p.R
        · exact mul_le_mul_of_nonneg_left ((Z _ le_rfl h2).2.trans σS) (p.P_nonneg h2.le)
        · rw [show p.L + 1 = p.R by omega, p.P_R, zero_mul, zero_mul]
      have a3 := e p.L le_rfl hLR.le
      rw [p.Q_L, zero_mul, sub_zero] at a3
      have a4 : p.d * gL ≤ p.a * (p.N - 1) * p.S := by
        rw [eS]
        exact mul_le_mul_of_nonneg_left ((F _ le_rfl hLR).trans (small _ hLR)) hd.le
      obtain ⟨t, ht⟩ : ∃ t, p.L = h + (t + 1) := ⟨p.L - h - 1, by omega⟩
      have ht' : (p.L : ℝ) = h + (t + 1) := by exact_mod_cast ht
      have eQ : p.Q h * p.ext g (h - 1) = p.Q h * (gL - ((t : ℝ) + 2) * p.S) := by
        rcases h with _ | h
        · simp [Q]
        · rw [Nat.add_sub_cancel, vL' h (by omega), ht']; push_cast; ring
      rw [eQ, vL h h1]
      have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have w0 : 0 ≤ p.b * ((p.m : ℝ) + (p.n - p.L) + (t + 1) - 1) + p.a * h -
          p.a * (p.N - 1) := by
        have hw : (p.L : ℝ) + 1 ≤ p.n := by unfold N at hkN; linarith
        have hm1 : (1 : ℝ) ≤ p.m := by exact_mod_cast p.hm
        have : p.b * ((p.m : ℝ) + (p.n - p.L) + (t + 1) - 1) + p.a * h - p.a * (p.N - 1) =
          p.a * p.x * ((p.m : ℝ) + (p.n - p.L) + t) := by
          unfold N; rw [p.hb, ht']; ring
        rw [this]
        exact mul_nonneg (mul_pos ha hx).le (by linarith)
      have w1 := mul_nonneg w0 hS
      have key : p.d * (μ - h) - (p.P h * (gL - ((p.L : ℝ) - h) * p.S) -
          p.Q h * (gL - ((t : ℝ) + 2) * p.S)) =
          (t + 1) * ((p.P (p.L + 1) * p.S - p.P (p.L + 1) * (g (p.L + 1) - g p.L)) +
            (t + 2) * ((p.a * (p.N - 1) * p.S - p.d * gL) +
              (p.b * ((p.m : ℝ) + (p.n - p.L) + (t + 1) - 1) + p.a * h - p.a * (p.N - 1)) *
                p.S)) := by
        have e1 : p.d * (μ - h) = p.P p.L * gL + (t + 1) * p.d := by
          rw [a3, ht']; ring
        rw [e1]
        have e2 : p.d = p.Dc p.L * gL - p.P (p.L + 1) * (g (p.L + 1) - g p.L) := a1.symm
        have e3 : (t + 1) * p.d = (t + 1) * (p.Dc p.L * gL -
          p.P (p.L + 1) * (g (p.L + 1) - g p.L)) := by rw [← e2]
        rw [e3]
        unfold Dc P Q N d
        rw [p.hb]
        push_cast
        rw [hLk, ht']
        ring
      have : 0 ≤ (t + 1 : ℝ) * ((p.P (p.L + 1) * p.S - p.P (p.L + 1) * (g (p.L + 1) - g p.L)) +
            (t + 2) * ((p.a * (p.N - 1) * p.S - p.d * gL) +
              (p.b * ((p.m : ℝ) + (p.n - p.L) + (t + 1) - 1) + p.a * h - p.a * (p.N - 1)) *
                p.S)) := by
        refine mul_nonneg (by linarith) (add_nonneg (by linarith) (mul_nonneg (by linarith) ?_))
        linarith
      linarith
    · by_cases h2 : h ≤ p.R
      · -- on the support
        rw [← e h (by omega) h2]
        have c1 : p.P h * p.ext g h = p.P h * g h := by
          rcases h2.lt_or_eq with h3 | h3
          · rw [vM h (by omega) h3]
          · rw [h3, p.P_R]; ring
        have c2 : p.Q h * p.ext g (h - 1) = p.Q h * g (h - 1) := by
          by_cases h3 : h = p.L
          · rw [h3, p.Q_L]; ring
          · rw [vM (h - 1) (by omega) (by omega)]
        rw [c1, c2]
      · -- right
        have hRn : p.R = p.n := by unfold R at h2 ⊢; omega
        obtain ⟨t, ht⟩ : ∃ t, h = p.R + (t + 1) := ⟨h - p.R - 1, by omega⟩
        have ht' : (h : ℝ) = p.n + (t + 1) := by rw [← hRn]; exact_mod_cast ht
        obtain ⟨r, hr⟩ : ∃ r, p.R = r + 1 := ⟨p.R - 1, by omega⟩
        have hr' : (p.n : ℝ) = r + 1 := by rw [← hRn]; exact_mod_cast hr
        have a1 := first e (by omega : p.L ≤ r) (by omega : r < p.R)
        rw [← hr, p.P_R, zero_mul, sub_zero] at a1
        have gr : g r = gR := by rw [hgR, hr]; rfl
        have a2 : p.Q r * (g r - g (r - 1)) ≤ p.Q r * p.σ g := by
          by_cases h3 : r = p.L
          · rw [h3, p.Q_L, zero_mul, zero_mul]
          · have := Z (r - 1) (by omega) (by omega)
            rw [Nat.sub_add_cancel (by omega)] at this
            exact mul_le_mul_of_nonneg_left this.2 (p.Q_nonneg (by omega))
        have a3 := e p.R hLR.le le_rfl
        rw [p.P_R, zero_mul, zero_sub, ← hgR] at a3
        have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have hk' : (h : ℝ) ≤ p.k := by exact_mod_cast hk
        rw [vR h (by omega), vR' (h - 1) (by omega)]
        have c1 : ((h - 1 : ℕ) : ℝ) = h - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [c1]
        have rR : (p.R : ℝ) = p.n := by rw [hRn]
        rw [rR] at a3 ⊢
        have key : p.d * (μ - h) - (p.P h * (gR + ((h : ℝ) - p.n + 1) * p.σ g) -
            p.Q h * (gR + ((h : ℝ) - 1 - p.n + 1) * p.σ g)) =
            (t + 1) * ((p.Q r * p.σ g - p.Q r * (g r - g (r - 1))) +
              (t + 2) * ((p.a * (p.N - 1) * p.σ g - p.d * gR) +
                p.a * p.x * ((p.k : ℝ) - h) * p.σ g) ) + 0 := by
          have e0 : p.Q p.R = p.a * p.n * ((p.m : ℝ) - p.k + p.n) := by unfold Q; rw [rR]
          have e1 : p.d * (μ - h) = -(p.Q p.R * gR) - (t + 1) * p.d := by rw [a3, ht']; ring
          have e3 : (t + 1) * p.d = (t + 1) * (p.Dc r * g r + p.Q r * (g r - g (r - 1))) := by
            rw [a1]
          rw [e1, e3, e0, gr]
          unfold Dc P Q N d
          rw [p.hb, ht', hr']
          ring
        have : 0 ≤ (t + 1 : ℝ) * ((p.Q r * p.σ g - p.Q r * (g r - g (r - 1))) +
              (t + 2) * ((p.a * (p.N - 1) * p.σ g - p.d * gR) +
                p.a * p.x * ((p.k : ℝ) - h) * p.σ g)) := by
          refine mul_nonneg (by linarith) (add_nonneg (by linarith) (mul_nonneg (by linarith) ?_))
          have := mul_nonneg (mul_nonneg (mul_pos ha hx).le (by linarith : 0 ≤ (p.k : ℝ) - h)) σ0
          linarith
        linarith
  · intro h hk
    have hk' : ((h + 1 : ℕ) : ℝ) ≤ p.k := by exact_mod_cast hk
    push_cast at hk'
    by_cases h1 : h < p.R
    · refine (lf h h1).trans ?_
      exact div_le_div_of_nonneg_left hx.le (by linarith) (by nlinarith)
    · rw [vR h (by omega)]
      have hR1 : ((p.R - 1 : ℕ) : ℝ) = p.R - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      have b := F (p.R - 1) (by omega) (by omega)
      rw [← hgR] at b
      unfold f at b
      rw [hR1] at b
      have hRk' : (p.R : ℝ) ≤ h := by exact_mod_cast (by omega : p.R ≤ h)
      set u : ℝ := (h : ℝ) - p.R + 1 with hu
      have u0 : 0 ≤ u := by linarith
      have uk : u + p.R ≤ p.k := by linarith
      have den : 0 < p.N + p.x * ((p.k : ℝ) - (p.R - 1)) := by nlinarith
      have N1 : 0 < p.N - 1 := by linarith
      have e1 : gR + u * p.σ g = gR * (1 + p.x * u / (p.N - 1)) := by
        unfold σ; rw [← hgR]; field_simp
      rw [e1]
      have s1 : 0 ≤ 1 + p.x * u / (p.N - 1) := by positivity
      refine (mul_le_mul_of_nonneg_right b s1).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ den (by linarith)]
      have s2 : p.N * (p.x * u / (p.N - 1)) ≤ p.x * (u + 1) := by
        rw [mul_div_assoc', div_le_iff₀ N1]
        have : u ≤ p.N - 1 := by
          have : (0 : ℝ) ≤ p.R := Nat.cast_nonneg _
          linarith
        nlinarith [mul_le_mul_of_nonneg_left this hx.le]
      have s3 : p.x * (u + 1) ≤ p.x * ((p.k : ℝ) - (p.R - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hx.le
      nlinarith [mul_le_mul_of_nonneg_left (s2.trans s3) hx.le]
  · intro hRn
    have a3 := e p.R hLR.le le_rfl
    rw [p.P_R, zero_mul, zero_sub] at a3
    rw [← hRn, vM (p.R - 1) (by omega) (by omega), ← a3]; ring
  · intro h hR
    have c1 : ((h - 1 : ℕ) : ℝ) = h - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [vR h hR, vR' (h - 1) (by omega), vM (p.R - 1) (by omega) (by omega), c1]
    unfold σ
    ring

end Par

end FixedSize.TwoClass
