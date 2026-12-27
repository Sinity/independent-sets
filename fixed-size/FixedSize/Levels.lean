import FixedSize.Weights

/-!
# The two insertion weights

`exists_weights` turns the edge values of `FixedSize.Weights` into the weights `U` and `V`.
-/

open Finset

noncomputable section

namespace FixedSize.TwoClass

/-- A term of the `j`-th coefficient of `(1 + a X) ^ m (1 + b X) ^ n`. -/
def W (a b : ℝ) (m n j h : ℕ) : ℝ := (n.choose h * b ^ h) * (m.choose (j - h) * a ^ (j - h))

/-- The `j`-th coefficient of `(1 + a X) ^ m (1 + b X) ^ n`. -/
def Bc (a b : ℝ) (m n j : ℕ) : ℝ := ∑ h ∈ range (j + 1), W a b m n j h

theorem choose_step (n h : ℕ) : (n.choose (h + 1) : ℝ) * (h + 1) = n.choose h * ((n : ℝ) - h) := by
  rcases Nat.le_total h n with hh | hh
  · rw [← Nat.cast_sub hh]; exact_mod_cast Nat.choose_succ_right_eq n h
  · rcases hh.eq_or_lt with h1 | h1
    · subst h1; simp
    · rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem W_high (a b : ℝ) (m n k h : ℕ) :
    ((h : ℝ) + 1) * W a b m n (k + 1) (h + 1) = b * ((n : ℝ) - h) * W a b m n k h := by
  unfold W
  rw [show k + 1 - (h + 1) = k - h by omega, pow_succ]
  linear_combination (b ^ h * b * (m.choose (k - h) * a ^ (k - h))) * choose_step n h

theorem W_low (a b : ℝ) (m n k h : ℕ) (hh : h ≤ k) :
    ((k : ℝ) + 1 - h) * W a b m n (k + 1) h = a * ((m : ℝ) - k + h) * W a b m n k h := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hh
  unfold W
  rw [show h + l + 1 - h = l + 1 by omega, show h + l - h = l by omega, pow_succ]
  push_cast
  linear_combination (n.choose h * b ^ h * a ^ l * a) * choose_step m l

theorem Bc_succ (a b : ℝ) (m n k : ℕ) : ((k : ℝ) + 1) * Bc a b m n (k + 1) =
    ∑ h ∈ range (k + 1), (b * ((n : ℝ) - h) + a * ((m : ℝ) - k + h)) * W a b m n k h := by
  have e1 : ((k : ℝ) + 1) * Bc a b m n (k + 1) =
      ∑ h ∈ range (k + 1 + 1), (h : ℝ) * W a b m n (k + 1) h +
      ∑ h ∈ range (k + 1 + 1), ((k : ℝ) + 1 - h) * W a b m n (k + 1) h := by
    unfold Bc
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun h _ => by ring
  rw [e1, sum_range_succ' (fun h => (h : ℝ) * W a b m n (k + 1) h),
    sum_range_succ (fun h => ((k : ℝ) + 1 - h) * W a b m n (k + 1) h)]
  push_cast
  rw [zero_mul, add_zero, sub_self, zero_mul, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun h hh => ?_
  rw [W_high, W_low a b m n k h (by have := mem_range.1 hh; omega)]
  ring

namespace Par

variable {p : Par}

/-- The benchmark weight of level `h`. -/
def w (p : Par) (h : ℕ) : ℝ := W p.a p.b p.m p.n p.k h

theorem w_nonneg (h : ℕ) : 0 ≤ p.w h := by
  have := p.ha; have := p.b_pos
  unfold w W; positivity

theorem w_pos {h : ℕ} (h1 : p.L ≤ h) (h2 : h ≤ p.R) : 0 < p.w h := by
  have := p.ha; have := p.b_pos
  have hn : h ≤ p.n := (le_min_iff.1 h2).1
  have hk : p.k - h ≤ p.m := by unfold L at h1; omega
  have := Nat.choose_pos hn; have := Nat.choose_pos hk
  unfold w W; positivity

theorem w_lt {h : ℕ} (h1 : h < p.L) : p.w h = 0 := by
  have : p.m < p.k - h := by unfold L at h1; omega
  unfold w W; rw [Nat.choose_eq_zero_of_lt this]; simp

theorem w_gt {h : ℕ} (h1 : p.R < h) (h2 : h ≤ p.k) : p.w h = 0 := by
  have : p.n < h := by unfold R at h1; omega
  unfold w W; rw [Nat.choose_eq_zero_of_lt this]; simp

theorem balance {h : ℕ} (hh : h < p.k) : p.w h * p.P h = p.w (h + 1) * p.Q (h + 1) := by
  obtain ⟨l, hl⟩ : ∃ l, p.k = h + 1 + l := ⟨p.k - h - 1, by omega⟩
  unfold w W P Q
  rw [hl, show h + 1 + l - h = l + 1 by omega, show h + 1 + l - (h + 1) = l by omega, pow_succ,
    pow_succ]
  push_cast
  have e1 := choose_step p.n h
  have e2 := choose_step p.m l
  linear_combination (p.b ^ h * p.b * p.a ^ l * p.a * p.n.choose h * ((p.n : ℝ) - h)) * e2 -
    (p.b ^ h * p.b * p.a ^ l * p.a * p.m.choose l * ((p.m : ℝ) - l)) * e1

/-- The mean number of large cliques in the benchmark. -/
def μ (p : Par) : ℝ := (∑ h ∈ range (p.k + 1), (h : ℝ) * p.w h) / Bc p.a p.b p.m p.n p.k

/-- The ratio of successive benchmark counts. -/
def D (p : Par) : ℝ := (p.k + 1) * Bc p.a p.b p.m p.n (p.k + 1) / Bc p.a p.b p.m p.n p.k

theorem Bc_pos : 0 < Bc p.a p.b p.m p.n p.k := by
  have h1 := w_pos (p := p) p.hLR.le le_rfl
  have h2 : p.R ≤ p.k := min_le_right _ _
  exact h1.trans_le (single_le_sum (f := p.w) (fun h _ => w_nonneg h) (mem_range.2 (by omega)))

theorem D_eq : p.D = p.a * p.m + p.b * p.n - p.a * p.k - p.d * p.μ := by
  have hB := (Bc_pos (p := p)).ne'
  unfold D μ
  rw [Bc_succ, eq_sub_iff_add_eq, ← mul_div_assoc, ← add_div, div_eq_iff hB, mul_sum]
  unfold Bc
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  unfold w d
  rw [p.hb]
  ring

/-- Forward solution of the equations. -/
def sol (p : Par) : ℕ → ℝ
  | 0 => p.d * p.μ / p.P 0
  | h + 1 => (p.d * (p.μ - (h + 1 : ℕ)) + p.Q (h + 1) * sol p h) / p.P (h + 1)

theorem sol_eq {h : ℕ} (hh : h < p.R) :
    p.P h * p.sol h - p.Q h * p.sol (h - 1) = p.d * (p.μ - h) := by
  have hP := (p.P_pos hh).ne'
  rcases h with _ | h
  · rw [sol, mul_div_cancel₀ _ hP]; simp [Q]
  · rw [sol, mul_div_cancel₀ _ hP, Nat.add_sub_cancel]; ring

theorem partial_sum : ∀ j, j < p.R →
    ∑ h ∈ range (j + 1), p.w h * (p.d * (p.μ - h)) = p.w j * p.P j * p.sol j := by
  intro j
  induction j with
  | zero =>
    intro hj
    have := sol_eq hj
    rw [sum_range_one, ← this]; simp [Q]; ring
  | succ j ih =>
    intro hj
    have hk : p.R ≤ p.k := min_le_right _ _
    rw [sum_range_succ, ih (by omega), balance (by omega), ← sol_eq hj, Nat.add_sub_cancel]
    ring

theorem sol_eqn : Eqn (p := p) p.sol p.μ := by
  intro h h1 h2
  rcases h2.lt_or_eq with h3 | h3
  · exact sol_eq h3
  subst h3
  have hLR := p.hLR
  have hk : p.R ≤ p.k := min_le_right _ _
  have total : ∑ h ∈ range (p.k + 1), p.w h * (p.d * (p.μ - h)) = 0 := by
    have hB := (Bc_pos (p := p)).ne'
    have e : p.μ * Bc p.a p.b p.m p.n p.k = ∑ h ∈ range (p.k + 1), (h : ℝ) * p.w h :=
      div_mul_cancel₀ _ hB
    have : ∑ h ∈ range (p.k + 1), p.w h * (p.d * (p.μ - h)) =
        p.d * (p.μ * Bc p.a p.b p.m p.n p.k - ∑ h ∈ range (p.k + 1), (h : ℝ) * p.w h) := by
      unfold Bc
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun h _ => by unfold w; ring
    rw [this, e]; ring
  have cut : ∑ h ∈ range (p.R + 1), p.w h * (p.d * (p.μ - h)) = 0 := by
    rw [← total]
    refine sum_subset (range_subset_range.2 (by omega)) fun h a1 a2 => ?_
    rw [w_gt (by have := mem_range.not.1 a2; omega) (by have := mem_range.1 a1; omega), zero_mul]
  obtain ⟨r, hr⟩ : ∃ r, p.R = r + 1 := ⟨p.R - 1, by omega⟩
  have hs := partial_sum (p := p) r (by omega)
  rw [sum_range_succ, hr, hs, balance (by omega)] at cut
  have hw := (w_pos (p := p) hLR.le le_rfl).ne'
  rw [hr] at hw
  rw [p.P_R, zero_mul, hr, Nat.add_sub_cancel]
  have : p.w (r + 1) * (p.d * (p.μ - ((r + 1 : ℕ) : ℝ)) + p.Q (r + 1) * p.sol r) = 0 := by
    linear_combination cut
  have := (mul_eq_zero.1 this).resolve_left hw
  linarith

theorem sol_nonneg : ∀ h, p.L ≤ h → h < p.R → 0 ≤ p.sol h := by
  have e := sol_eqn (p := p)
  have := max_principle (e := fun h => -p.sol h) (P := fun h => p.P (h + 1)) (Q := p.Q)
    (C := p.Dc) (L := p.L) (R := p.R) (fun h _ h2 => p.P_nonneg h2) (fun h h1 _ => p.Q_nonneg h1)
    (fun h hR => by rw [hR]; exact p.P_R) p.Q_L (fun h _ h2 => p.Dc_pos h2) fun h h1 h2 => by
      have a := first e h1 h2
      have := p.d_pos
      linarith
  intro h h1 h2
  have := this h h1 h2
  linarith

theorem exists_good (p : Par) : ∃ g, Good p g p.μ := ⟨_, extend sol_eqn sol_nonneg⟩

/-! ### The weights -/

/-- What the exchange argument uses. -/
structure Wts (p : Par) (U V : ℕ → ℝ) : Prop where
  out : ∀ h ≤ p.k, p.D ≤ p.b * ((p.n : ℝ) - h) * U h + p.a * ((p.m : ℝ) - p.k + h) * V h
  inc : ∀ h ≤ p.k + 1, (h : ℝ) * U (h - 1) + ((p.k : ℝ) + 1 - h) * V h ≤ p.k + 1
  V_ge : ∀ h ≤ p.k, 1 ≤ V h
  V_le : ∀ h ≤ p.k, V h ≤ (1 + p.x) * U h
  UV : ∀ h ≤ p.k, U h ≤ V h
  step : ∀ h, h + 1 ≤ p.k → V (h + 1) - U (h + 1) - (V h - U h) ≤ (p.k - 1) * p.S
  low : ∀ h, h + 1 ≤ p.k → 0 < V (h + 1) - U (h + 1) - (V h - U h) →
    (p.k : ℝ) - (h + 1) * (p.k - (h + 1)) * p.S ≤ (2 * p.k - (h + 1)) * U (h + 1)

def U0 (p : Par) (g : ℕ → ℝ) (h : ℕ) : ℝ := 1 - ((p.k : ℝ) - h) * g h
def V0 (g : ℕ → ℝ) (h : ℕ) : ℝ := 1 + (h : ℝ) * g (h - 1)

variable {g : ℕ → ℝ}

theorem Good.V0_ge (G : Good p g p.μ) {h : ℕ} (hh : h ≤ p.k) : 1 ≤ V0 g h := by
  rcases h with _ | h
  · simp [V0]
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (h + 1)) (G.nonneg h (by omega))
    simp only [V0, Nat.add_sub_cancel]; linarith

theorem Good.out0 (G : Good p g p.μ) {h : ℕ} (hh : h ≤ p.k) :
    p.D ≤ p.b * ((p.n : ℝ) - h) * p.U0 g h + p.a * ((p.m : ℝ) - p.k + h) * V0 g h := by
  have := G.drift h hh
  rw [D_eq]
  unfold P Q at this
  have e : p.b * ((p.n : ℝ) - h) * p.U0 g h + p.a * ((p.m : ℝ) - p.k + h) * V0 g h =
      p.a * p.m + p.b * p.n - p.a * p.k - p.d * h - (p.b * ((p.k : ℝ) - h) * ((p.n : ℝ) - h) * g h -
        p.a * h * ((p.m : ℝ) - p.k + h) * g (h - 1)) := by
    unfold U0 V0 d; rw [p.hb]; ring
  rw [e]; linarith

theorem Good.UV0 (G : Good p g p.μ) {h : ℕ} (hh : h ≤ p.k) : p.U0 g h ≤ V0 g h := by
  refine le_trans ?_ (G.V0_ge hh)
  unfold U0
  rcases hh.lt_or_eq with h1 | h1
  · have : (h : ℝ) ≤ p.k := by exact_mod_cast hh
    have := mul_nonneg (by linarith : 0 ≤ (p.k : ℝ) - h) (G.nonneg h h1)
    linarith
  · rw [h1]; simp

theorem inc0 {h : ℕ} : (h : ℝ) * p.U0 g (h - 1) + ((p.k : ℝ) + 1 - h) * V0 g h = p.k + 1 := by
  rcases h with _ | h
  · simp [V0]
  · simp only [U0, V0, Nat.add_sub_cancel]; push_cast; ring

theorem Good.step0 (G : Good p g p.μ) {h : ℕ} (hh : h + 1 ≤ p.k) :
    V0 g (h + 1) - p.U0 g (h + 1) - (V0 g h - p.U0 g h) ≤ (p.k - 1) * p.S := by
  have e : V0 g (h + 1) - p.U0 g (h + 1) - (V0 g h - p.U0 g h) =
      ((p.k : ℝ) - (h + 1)) * (g (h + 1) - g h) + h * (g h - g (h - 1)) := by
    simp only [U0, V0, Nat.add_sub_cancel]; push_cast; ring
  rw [e]
  have h' : (h : ℝ) + 1 ≤ p.k := by exact_mod_cast hh
  have a1 : ((p.k : ℝ) - (h + 1)) * (g (h + 1) - g h) ≤ ((p.k : ℝ) - (h + 1)) * p.S := by
    rcases hh.lt_or_eq with h1 | h1
    · exact mul_le_mul_of_nonneg_left (G.slope h h1) (by linarith)
    · have : (h : ℝ) + 1 = p.k := by exact_mod_cast h1
      rw [this]; simp
  have a2 : (h : ℝ) * (g h - g (h - 1)) ≤ h * p.S := by
    rcases h with _ | h
    · simp
    · exact mul_le_mul_of_nonneg_left (G.slope h (by omega)) (Nat.cast_nonneg _)
  linarith

/-- The lower bound for the weight of a large class at a level with a positive increment. -/
theorem Good.low0 (G : Good p g p.μ) {h : ℕ} {u : ℝ} (hh : h + 1 ≤ p.k)
    (h1 : p.U0 g (h + 1) ≤ u) (h2 : V0 g (h + 1) ≤ (1 + p.x) * u) :
    (p.k : ℝ) - (h + 1) * (p.k - (h + 1)) * p.S ≤ (2 * p.k - (h + 1)) * u := by
  have h' : (h : ℝ) + 1 ≤ p.k := by exact_mod_cast hh
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have v1 := G.V0_ge hh
  have hx := p.hx; have hx1 := p.hx1
  have u0 : 0 < u := by
    by_contra hu
    push Not at hu
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + p.x) hu
    linarith
  have h3 : V0 g (h + 1) ≤ 2 * u := h2.trans (mul_le_mul_of_nonneg_right (by linarith) u0.le)
  simp only [U0, V0, Nat.add_sub_cancel] at h1 h3
  push_cast at h1 h3
  have s : ((p.k : ℝ) - (h + 1)) * (g (h + 1) - g h) ≤ ((p.k : ℝ) - (h + 1)) * p.S := by
    rcases hh.lt_or_eq with h4 | h4
    · exact mul_le_mul_of_nonneg_left (G.slope h h4) (by linarith)
    · have : (h : ℝ) + 1 = p.k := by exact_mod_cast h4
      rw [this]; simp
  have a1 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ (p.k : ℝ) - (h + 1))
  have a2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ (h : ℝ) + 1)
  have a3 := mul_le_mul_of_nonneg_left s (by linarith : 0 ≤ (h : ℝ) + 1)
  nlinarith

theorem Good.V_le0 (G : Good p g p.μ) {h : ℕ} (hh : h < p.R ∨ h = p.k) :
    V0 g h ≤ (1 + p.x) * p.U0 g h := by
  have hx := p.hx
  have hN := p.hkN'
  have k1 := p.k1
  rcases hh with hh | rfl
  · obtain ⟨r1, r2⟩ := p.le_R hh.le
    have hk : p.R ≤ p.k := min_le_right _ _
    have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    have a1 : (h : ℝ) * g (h - 1) ≤ h * g h := by
      rcases h with _ | h
      · simp
      · have := G.mono h (by omega)
        exact mul_le_mul_of_nonneg_left (by simp only [Nat.add_sub_cancel]; linarith) h0
    have a2 := G.le_f h hh
    have den := f_den (p := p) (h := h) (by omega)
    unfold f at a2
    rw [le_div_iff₀ den] at a2
    have a3 := mul_nonneg (G.nonneg h (by omega)) (by linarith : 0 ≤ p.N - p.k)
    unfold U0 V0
    nlinarith
  · have a := G.le_N (p.k - 1) (by have := p.hk; omega)
    rw [le_div_iff₀ (by linarith)] at a
    have b := mul_nonneg (G.nonneg (p.k - 1) (by have := p.hk; omega))
      (by linarith : 0 ≤ p.N - p.k)
    unfold U0 V0
    nlinarith

theorem exists_weights (p : Par) : ∃ U V, Wts p U V := by
  obtain ⟨g, G⟩ := p.exists_good
  have hx := p.hx
  have hx1 := p.hx1
  have ha := p.ha
  have hN := p.hkN'
  have k1 := p.k1
  have N2 := p.N2
  by_cases bad : ∃ h, h ≤ p.k ∧ (1 + p.x) * p.U0 g h < V0 g h
  swap
  · push Not at bad
    exact ⟨p.U0 g, V0 g, fun h hh => G.out0 hh, fun h _ => inc0.le, fun h hh => G.V0_ge hh, bad,
      fun h hh => G.UV0 hh,
      fun h hh => G.step0 hh, fun h hh _ => G.low0 hh le_rfl (bad _ hh)⟩
  classical
  set j := Nat.find bad with hj
  obtain ⟨jk, jbad⟩ := Nat.find_spec bad
  rw [← hj] at jk jbad
  have jmin (h : ℕ) (hh : h < j) : V0 g h ≤ (1 + p.x) * p.U0 g h := by
    have := Nat.find_min bad hh
    push Not at this
    exact this (by omega)
  have jR : p.R ≤ j := by
    by_contra h1
    exact absurd (G.V_le0 (Or.inl (not_le.1 h1))) (not_le.2 jbad)
  have jk' : j < p.k := by
    refine lt_of_le_of_ne jk fun h1 => ?_
    exact absurd (G.V_le0 (Or.inr h1)) (not_le.2 jbad)
  have Rn : p.R = p.n := by unfold R at jR ⊢; omega
  have n1 := p.hn
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  set v := V0 g j with hv
  have v1 : 1 ≤ v := G.V0_ge jk
  have x1 : 0 < 1 + p.x := by linarith
  set u := v / (1 + p.x) with hu
  have uv : (1 + p.x) * u = v := mul_div_cancel₀ _ x1.ne'
  have u0 : 0 < u := div_pos (by linarith) x1
  have uU : p.U0 g j ≤ u := by
    rw [hu, le_div_iff₀ x1]; linarith
  have jk'' : (j : ℝ) + 1 ≤ p.k := by exact_mod_cast jk'
  have ij : (j : ℝ) = i + 1 := by exact_mod_cast hi
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  -- monotonicity from `n` on
  have gmono : ∀ t, p.n - 1 + t ≤ i → g (p.n - 1) ≤ g (p.n - 1 + t) := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih =>
      intro ht
      have := G.mono (p.n - 1 + t) (by omega)
      have := ih (by omega)
      rw [← add_assoc]; linarith
  have gi : g (p.n - 1) ≤ g i := by
    have := gmono (i - (p.n - 1)) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  have g0 := G.nonneg (p.n - 1) (by omega)
  have vi : v = 1 + ((i : ℝ) + 1) * g i := by
    rw [hv, hi]; simp [V0]
  -- the outgoing condition for the frozen weights
  have Dv : p.D ≤ p.a * (p.N - p.k) * v := by
    have t := G.top Rn
    have : p.D = p.a * (p.N - p.k) * (1 + p.n * g (p.n - 1)) := by
      rw [D_eq]; unfold Q at t; unfold N
      rw [p.hb]
      have : p.d * p.μ = p.d * p.n - p.a * p.n * ((p.m : ℝ) - p.k + p.n) * g (p.n - 1) := by
        linear_combination -t
      rw [this]; unfold d; ring
    rw [this, vi]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ha.le (by linarith))
    have : (p.n : ℝ) ≤ i + 1 := by exact_mod_cast (by omega : p.n ≤ i + 1)
    have := mul_le_mul this gi g0 (by linarith)
    linarith
  -- the incoming condition after the first frozen level
  have key : ((j : ℝ) + 1) * u + ((p.k : ℝ) - j) * v ≤ p.k + 1 := by
    have e := inc0 (p := p) (g := g) (h := j)
    rw [← hv, hi, Nat.add_sub_cancel, ← hi] at e
    suffices s : ((j : ℝ) + 1) * u ≤ j * p.U0 g i + v by linarith
    rcases jR.eq_or_lt with h1 | h1
    · -- `j = n`
      have b := G.le_f i (by omega)
      have den := f_den (p := p) (h := i) (by omega)
      unfold f at b
      rw [le_div_iff₀ den] at b
      have c := mul_nonneg (G.nonneg i (by omega)) (by linarith : 0 ≤ p.N - (p.k + 1))
      have : u ≤ p.U0 g i := by
        rw [hu, div_le_iff₀ x1, vi]; unfold U0; nlinarith
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) j)
      have : u ≤ v := by rw [← uv]; nlinarith
      linarith
    · -- `j > n`
      have b := jmin i (by omega)
      have r := G.right i (by omega)
      rw [Rn] at r
      have N1 : 0 < p.N - 1 := by linarith
      have r' : i * (g i - g (i - 1)) ≤ p.x * g i := by
        rw [r, ← mul_div_assoc, div_le_iff₀ N1]
        have c1 : (i : ℝ) ≤ p.N - 1 := by linarith
        have c2 := mul_le_mul_of_nonneg_left gi hx.le
        have c3 := mul_nonneg hx.le (g0.trans gi)
        calc (i : ℝ) * (p.x * g (p.n - 1)) ≤ i * (p.x * g i) := mul_le_mul_of_nonneg_left c2 i0
          _ ≤ (p.N - 1) * (p.x * g i) := mul_le_mul_of_nonneg_right c1 c3
          _ = _ := by ring
      have q : ((i : ℝ) + 1) * g i ≤ p.x := by
        have := G.le_N i (by omega)
        rw [le_div_iff₀ (by linarith)] at this
        have := mul_nonneg (G.nonneg i (by omega)) (by linarith : 0 ≤ p.N - (i + 1))
        nlinarith
      have vi' : V0 g i = 1 + i * g (i - 1) := rfl
      have s1 : ((j : ℝ) + 1) * v ≤ j * V0 g i + (1 + p.x) * v := by
        rw [vi', vi, ij]
        nlinarith [mul_le_mul_of_nonneg_left r' (by linarith : 0 ≤ (i : ℝ) + 1)]
      have s2 := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) j)
      rw [← uv] at s1 ⊢
      refine le_of_mul_le_mul_left ?_ x1
      rw [uv] at s1 ⊢
      calc (1 + p.x) * (((j : ℝ) + 1) * u) = ((j : ℝ) + 1) * v := by rw [← uv]; ring
        _ ≤ _ := s1
        _ ≤ _ := by linarith
  refine ⟨fun h => if h < j then p.U0 g h else u, fun h => if h < j then V0 g h else v,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    by_cases h1 : h < j
    · simp only [ite_eq_left h1]; exact G.out0 hh
    · simp only [ite_eq_right h1]
      have : p.b * ((p.n : ℝ) - h) * u + p.a * ((p.m : ℝ) - p.k + h) * v =
          p.a * (p.N - p.k) * v := by
        rw [p.hb, ← uv]; unfold N; ring
      rw [this]; exact Dv
  · intro h hh
    have e := inc0 (p := p) (g := g) (h := h)
    by_cases h1 : h < j
    · simp only [ite_eq_left h1, ite_eq_left (show h - 1 < j by omega)]; exact e.le
    · by_cases h2 : h = j
      · subst h2
        simp only [ite_eq_right h1, ite_eq_left (show j - 1 < j by omega)]
        exact e.le
      · simp only [ite_eq_right h1, ite_eq_right (show ¬ h - 1 < j by omega)]
        have h3 : (j : ℝ) + 1 ≤ h := by exact_mod_cast (by omega : j + 1 ≤ h)
        have h4 : u ≤ v := by rw [← uv]; nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)]
  · intro h hh
    by_cases h1 : h < j
    · simp only [ite_eq_left h1]; exact G.V0_ge hh
    · simp only [ite_eq_right h1]; exact v1
  · intro h hh
    by_cases h1 : h < j
    · simp only [ite_eq_left h1]; exact jmin h h1
    · simp only [ite_eq_right h1]; exact uv.ge
  · intro h hh
    by_cases h1 : h < j
    · simp only [ite_eq_left h1]; exact G.UV0 hh
    · simp only [ite_eq_right h1]; rw [← uv]; nlinarith
  · intro h hh
    by_cases h1 : h + 1 < j
    · simp only [ite_eq_left h1, ite_eq_left (show h < j by omega)]; exact G.step0 hh
    · by_cases h2 : h < j
      · have h3 : h + 1 = j := by omega
        simp only [ite_eq_right h1, ite_eq_left h2]
        have := G.step0 hh
        rw [h3, ← hv] at this
        linarith
      · simp only [ite_eq_right h1, ite_eq_right h2, sub_self]
        exact mul_nonneg (by linarith) p.S_nonneg
  · intro h hh hpos
    by_cases h1 : h + 1 < j
    · simp only [ite_eq_left h1]; exact G.low0 hh le_rfl (jmin _ h1)
    · by_cases h2 : h < j
      · have h3 : h + 1 = j := by omega
        simp only [ite_eq_right h1]
        exact G.low0 hh (h3 ▸ uU) (by rw [h3, uv])
      · simp only [ite_eq_right h1, ite_eq_right h2, sub_self, lt_irrefl] at hpos

end Par

end FixedSize.TwoClass
