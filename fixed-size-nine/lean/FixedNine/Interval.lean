import FixedNine.Free

/-!
# The inequality between supply and demand

`test` compares both sides on an interval by monotonicity, in rational arithmetic. `bis` bisects.
-/

noncomputable section

namespace FixedSize.Nine

/-- Reserves in the two cases. -/
def resv (s e : ℕ) : ℕ := if e = 0 then ord s else flg s

def gdQ (i j : ℕ) (x : ℚ) : ℚ := 1 / (i + x) ^ 2 - 1 / (j + x) ^ 2

def GamQ (b a : ℕ) (x : ℚ) : ℚ := if a = 0 then 9 / 4 * gdQ 2 10 x else
  max (9 / 4 * gdQ 2 10 x) (max (((b - a : ℕ) : ℚ) * gdQ a 10 x)
    (((a - 1 : ℕ) : ℚ) * gdQ 2 (max 2 a) x))

def slopeQ (s e : ℕ) (a v : ℚ) : ℚ :=
  1 / 30 * (1 - ((s : ℚ) - 3) * (10 - s) / (s * (s + a))) +
    1 / 15 * ((2 - e) / (10 + v) + e / (s - 1 + v) - 1 / (s + a))

def test (q k s e : ℕ) (a b : ℚ) : Bool :=
  let d : ℚ := 10 / k
  let v := b + d
  decide (0 ≤ slopeQ s e a v) &&
  decide (((k : ℚ) + 1) / k * ((s - 1) * GamQ 9 q a + b * GamQ 10 q (a - 2 * d) +
      e * max (8 + b) (2 * b) * GamQ 9 q (a - d)) + 2 * e * gdQ 2 10 (a - 2 * d) ≤
    (k - 1) * ((slopeQ s e a v + resv s e / 100000 / v) / (1 + v / 2 + v ^ 2 / 30)))

def bis (q k s e : ℕ) : ℕ → ℚ → ℚ → Bool
  | 0, a, b => test q k s e a b
  | n + 1, a, b => test q k s e a b ||
      (bis q k s e n a ((a + b) / 2) && bis q k s e n ((a + b) / 2) b)

/-- All cases for complete components of order `q`, rank `k` and ratios from `L` to `U`. -/
def cert (q k : ℕ) (L U : ℚ) (n : ℕ) : Bool := (List.range 8).all fun s => (List.range 2).all fun e =>
  bis q k (s + 3) e n L U

/-! ### Real form -/

def slope (s e : ℕ) (a v : ℝ) : ℝ :=
  1 / 30 * (1 - ((s : ℝ) - 3) * (10 - s) / (s * (s + a))) +
    1 / 15 * ((2 - e) / (10 + v) + e / (s - 1 + v) - 1 / (s + a))

theorem gdQ_cast (i j : ℕ) (x : ℚ) : ((gdQ i j x : ℚ) : ℝ) = gd i j x := by
  unfold gdQ gd; push_cast; rfl

theorem GamQ_cast (b a : ℕ) (x : ℚ) : ((GamQ b a x : ℚ) : ℝ) = Gam b a x := by
  unfold GamQ Gam gg
  split_ifs <;> push_cast [gdQ_cast] <;> rfl

theorem slopeQ_cast (s e : ℕ) (a v : ℚ) : ((slopeQ s e a v : ℚ) : ℝ) = slope s e a v := by
  unfold slopeQ slope; push_cast; ring

theorem slope_mono {s e : ℕ} (hs : 3 ≤ s) (hs' : s ≤ 10) (he : e ≤ 1) {a u v w : ℝ} (ha : 0 ≤ a)
    (hau : a ≤ u) (hv : 0 ≤ v) (hvw : v ≤ w) : slope s e a w ≤ slope s e u v := by
  have s3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have s10 : (s : ℝ) ≤ 10 := by exact_mod_cast hs'
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have e1 : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have t1 : ((s : ℝ) - 3) * (10 - s) / (s * (s + u)) ≤ ((s : ℝ) - 3) * (10 - s) / (s * (s + a)) :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have t2 : (2 - (e : ℝ)) / (10 + w) ≤ (2 - e) / (10 + v) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have t3 : (e : ℝ) / (s - 1 + w) ≤ e / (s - 1 + v) :=
    div_le_div_of_nonneg_left e0 (by linarith) (by linarith)
  have t4 : 1 / ((s : ℝ) + u) ≤ 1 / (s + a) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  unfold slope
  linarith

/-- What the scalar check gives at one ratio `u`. -/
def Fine (q k s e : ℕ) (u : ℝ) : Prop :=
  0 ≤ slope s e u (u + 10 / k) ∧
  ((k : ℝ) + 1) / k * (((s : ℝ) - 1) * Gam 9 q u + u * Gam 10 q (u - 2 * (10 / k)) +
      e * max (8 + u) (2 * u) * Gam 9 q (u - 10 / k)) + 2 * e * gg (u - 2 * (10 / k)) ≤
    (k - 1) * ((slope s e u (u + 10 / k) + resv s e / 100000 / (u + 10 / k)) / Lz (u + 10 / k))

theorem test_fine {q k s e : ℕ} (hq : q ≤ 10) (hk : 100 ≤ k) (hs : 3 ≤ s) (hs' : s ≤ 10) (he : e ≤ 1) {a b : ℚ}
    (ha : 0 ≤ a) (h : test q k s e a b = true) {u : ℝ} (h1 : (a : ℝ) ≤ u) (h2 : u ≤ b) :
    Fine q k s e u := by
  unfold test at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨t1, t2⟩ := h
  have t1' : ((0 : ℚ) : ℝ) ≤ (slopeQ s e a (b + 10 / k) : ℚ) := by exact_mod_cast t1
  have t2' := (Rat.cast_le (K := ℝ)).2 t2
  push_cast [gdQ_cast, GamQ_cast, slopeQ_cast] at t1' t2'
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hk' : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have s3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hd0 : (0 : ℝ) < 10 / k := by positivity
  have hd1 : (10 : ℝ) / k ≤ 1 / 10 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  set d : ℝ := 10 / k
  have u0 : 0 ≤ u := ha'.trans h1
  have sl := slope_mono hs hs' he ha' h1 (by linarith : 0 ≤ u + d) (by linarith : u + d ≤ b + d)
  refine ⟨t1'.trans sl, ?_⟩
  have g1 : Gam 9 q u ≤ Gam 9 q a := Gam_anti hq (by linarith) h1
  have g2 : Gam 10 q (u - 2 * d) ≤ Gam 10 q (a - 2 * d) := Gam_anti hq (by linarith) (by linarith)
  have g2' : gg (u - 2 * d) ≤ gg (a - 2 * d) := gg_anti (by linarith) (by linarith)
  have g3 : Gam 9 q (u - d) ≤ Gam 9 q (a - d) := Gam_anti hq (by linarith) (by linarith)
  have p2 : 0 ≤ Gam 10 q (u - 2 * d) := Gam_nonneg (by linarith)
  have p3 : 0 ≤ Gam 9 q (u - d) := Gam_nonneg (by linarith)
  have m1 : ((s : ℝ) - 1) * Gam 9 q u ≤ (s - 1) * Gam 9 q a := mul_le_mul_of_nonneg_left g1 (by linarith)
  have m2 : u * Gam 10 q (u - 2 * d) ≤ b * Gam 10 q (a - 2 * d) := mul_le_mul h2 g2 p2 (by linarith)
  have mx : max (8 + u) (2 * u) ≤ max (8 + (b : ℝ)) (2 * b) :=
    max_le_max (by linarith) (by linarith)
  have mx0 : 0 ≤ max (8 + u) (2 * u) := le_max_of_le_left (by linarith)
  have m3 : e * max (8 + u) (2 * u) * Gam 9 q (u - d) ≤
      e * max (8 + (b : ℝ)) (2 * b) * Gam 9 q (a - d) :=
    mul_le_mul (mul_le_mul_of_nonneg_left mx e0) g3 p3 (mul_nonneg e0 (mx0.trans mx))
  have m4 : 2 * (e : ℝ) * gg (u - 2 * d) ≤ 2 * e * gg (a - 2 * d) :=
    mul_le_mul_of_nonneg_left g2' (by linarith)
  have m5 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add m1 m2) m3)
    (by positivity : 0 ≤ ((k : ℝ) + 1) / k)
  have r1 : (resv s e : ℝ) / 100000 / (b + d) ≤ resv s e / 100000 / (u + d) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have L1 : Lz (u + d) ≤ Lz (b + d) := Lz_mono (by linarith) (by linarith)
  have L0 : 0 < Lz (u + d) := Lz_pos (by linarith)
  have qq : (slope s e a (b + d) + resv s e / 100000 / (b + d)) / Lz (b + d) ≤
      (slope s e u (u + d) + resv s e / 100000 / (u + d)) / Lz (u + d) :=
    div_le_div₀ (add_nonneg (t1'.trans sl) (by positivity)) (add_le_add sl r1) L0 L1
  have q' := mul_le_mul_of_nonneg_left qq (by linarith : 0 ≤ (k : ℝ) - 1)
  have t3 : ((k : ℝ) + 1) / k * (((s : ℝ) - 1) * Gam 9 q a + b * Gam 10 q (a - 2 * d) +
      e * max (8 + (b : ℝ)) (2 * b) * Gam 9 q (a - d)) + 2 * e * gg (a - 2 * d) ≤
      (k - 1) * ((slope s e a (b + d) + resv s e / 100000 / (b + d)) / Lz (b + d)) := t2'
  linarith

theorem bis_fine {q k s e : ℕ} (hq : q ≤ 10) (hk : 100 ≤ k) (hs : 3 ≤ s) (hs' : s ≤ 10) (he : e ≤ 1)
    (n : ℕ) : ∀ {a b : ℚ}, 0 ≤ a → a ≤ b → bis q k s e n a b = true → ∀ {u : ℝ}, (a : ℝ) ≤ u → u ≤ b →
      Fine q k s e u := by
  induction n with
  | zero => exact fun ha _ h u h1 h2 => test_fine hq hk hs hs' he ha h h1 h2
  | succ n ih =>
    intro a b ha hab h u h1 h2
    rw [bis, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h'⟩
    · exact test_fine hq hk hs hs' he ha h h1 h2
    · rcases le_total u ((a + b) / 2 : ℚ) with hu | hu
      · exact ih ha (by linarith) h h1 hu
      · exact ih (by linarith) (by linarith) h' hu h2

/-- The scalar inequality in all cases that occur. -/
def AllFine (q k₀ : ℕ) (L U : ℝ) : Prop := ∀ s e : ℕ, 3 ≤ s → s ≤ 10 → e ≤ 1 → ∀ u : ℝ, L ≤ u → u ≤ U →
  Fine q k₀ s e u

theorem cert_fine {q k n : ℕ} {L U : ℚ} (hq : q ≤ 10) (hk : 100 ≤ k) (hL : 0 ≤ L) (hLU : L ≤ U)
    (h : cert q k L U n = true) : AllFine q k L U := by
  intro s e hs hs' he u h0 h1
  unfold cert at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (s - 3) (by omega) e (by omega)
  rw [Nat.sub_add_cancel hs] at this
  exact bis_fine hq hk hs hs' he n hL hLU this h0 h1

/-- One deletion pays its part, for every larger `k`. -/
theorem Fine.deletion {q k₀ s e : ℕ} {u : ℝ} (hq : q ≤ 10) (h : Fine q k₀ s e u) (hk₀ : 100 ≤ k₀)
    (hs : 3 ≤ s) (hs' : s ≤ 10) (he : e ≤ 1) (hu : 0 ≤ u) {k : ℕ} (hk : k₀ ≤ k) {c : ℝ} (h1 : u < c)
    (h2 : c ≤ u + 10 / k) :
    0 ≤ slope s e c c ∧
    ((k : ℝ) + 1) / k * (((s : ℝ) - 1) * Gam 9 q u + u * Gam 10 q (u - 20 / k) +
      e * max (8 + u) (2 * u) * Gam 9 q (u - 10 / k)) + 2 * e * gg (c - 20 / k) ≤
    (k - 1) * ((slope s e c c + resv s e / 100000 / c) / Lz c) := by
  obtain ⟨f1, f2⟩ := h
  have k0 : (100 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have kk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have s3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have d1 : (10 : ℝ) / k ≤ 10 / k₀ := div_le_div_of_nonneg_left (by norm_num) (by linarith) kk
  have d2 : (10 : ℝ) / k₀ ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have d3 : (20 : ℝ) / k = 2 * (10 / k) := by ring
  have d4 : (0 : ℝ) < 10 / k := by have : (0 : ℝ) < k := by linarith
                                   positivity
  rw [d3]
  set d : ℝ := 10 / k
  set d' : ℝ := 10 / k₀
  have c0 : 0 < c := by linarith
  have sl := slope_mono hs hs' he hu h1.le c0.le (by linarith : c ≤ u + d')
  refine ⟨f1.trans sl, ?_⟩
  have g2 : Gam 10 q (u - 2 * d) ≤ Gam 10 q (u - 2 * d') := Gam_anti hq (by linarith) (by linarith)
  have g3 : Gam 9 q (u - d) ≤ Gam 9 q (u - d') := Gam_anti hq (by linarith) (by linarith)
  have g4 : gg (c - 2 * d) ≤ gg (u - 2 * d') := gg_anti (by linarith) (by linarith)
  have p1 : 0 ≤ Gam 9 q u := Gam_nonneg (by linarith)
  have p2 : 0 ≤ Gam 10 q (u - 2 * d') := Gam_nonneg (by linarith)
  have p3 : 0 ≤ Gam 9 q (u - d') := Gam_nonneg (by linarith)
  have mx0 : 0 ≤ max (8 + u) (2 * u) := le_max_of_le_left (by linarith)
  have m2 := mul_le_mul_of_nonneg_left g2 hu
  have m3 := mul_le_mul_of_nonneg_left g3 (mul_nonneg e0 mx0)
  have m4 := mul_le_mul_of_nonneg_left g4 (by linarith : 0 ≤ 2 * (e : ℝ))
  have D0 : 0 ≤ ((s : ℝ) - 1) * Gam 9 q u + u * Gam 10 q (u - 2 * d') + e * max (8 + u) (2 * u) *
      Gam 9 q (u - d') := by
    have a := mul_nonneg (by linarith : 0 ≤ (s : ℝ) - 1) p1
    have b := mul_nonneg hu p2
    have c := mul_nonneg (mul_nonneg e0 mx0) p3
    linarith
  have co : ((k : ℝ) + 1) / k ≤ ((k₀ : ℝ) + 1) / k₀ := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have m5 := mul_le_mul co (add_le_add (add_le_add (le_refl (((s : ℝ) - 1) * Gam 9 q u)) m2) m3)
    ?_ (by positivity : 0 ≤ ((k₀ : ℝ) + 1) / k₀)
  · have r1 : (resv s e : ℝ) / 100000 / (u + d') ≤ resv s e / 100000 / c :=
      div_le_div_of_nonneg_left (by positivity) c0 (by linarith)
    have L1 : Lz c ≤ Lz (u + d') := Lz_mono c0.le (by linarith)
    have q : (slope s e u (u + d') + resv s e / 100000 / (u + d')) / Lz (u + d') ≤
        (slope s e c c + resv s e / 100000 / c) / Lz c :=
      div_le_div₀ (add_nonneg (f1.trans sl) (by positivity)) (add_le_add sl r1) (Lz_pos c0.le) L1
    have q0 : 0 ≤ (slope s e c c + resv s e / 100000 / c) / Lz c :=
      div_nonneg (add_nonneg (f1.trans sl) (by positivity)) (Lz_pos c0.le).le
    have q' := mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ (k₀ : ℝ) - 1)
    have q'' := mul_le_mul_of_nonneg_right (by linarith : (k₀ : ℝ) - 1 ≤ k - 1) q0
    linarith
  · have a := mul_nonneg (by linarith : 0 ≤ (s : ℝ) - 1) p1
    have b := mul_nonneg hu (Gam_nonneg (b := 10) (a := q) (by linarith : -1 < u - 2 * d))
    have c := mul_nonneg (mul_nonneg e0 mx0) (Gam_nonneg (b := 9) (a := q) (by linarith : -1 < u - d))
    linarith

end FixedSize.Nine
