import FixedSize.ScalarData

/-!
# The scalar inequalities for real parameters
-/

noncomputable section

namespace FixedSize

/-- The price as a function of `c`. -/
def price (c : ℝ) : ℝ :=
  if c < 15 / 100 then 150 / 1000 else if c < 40 / 100 then 135 / 1000
  else if c < 69 / 100 then 115 / 1000 else if c < 101 / 100 then 95 / 1000
  else if c < 156 / 100 then 70 / 1000 else if c < 210 / 100 then 50 / 1000
  else if c < 310 / 100 then 30 / 1000 else 0

theorem price_nonneg (c : ℝ) : 0 ≤ price c := by
  unfold price; split_ifs <;> norm_num

theorem price_le (c : ℝ) : price c ≤ 150 / 1000 := by
  unfold price; split_ifs <;> norm_num

theorem price_anti {c d : ℝ} (h : c ≤ d) : price d ≤ price c := by
  unfold price; split_ifs <;> first | linarith | norm_num

theorem price_150 {c : ℝ} (h' : c < 15 / 100) : price c = 150 / 1000 := by
  unfold price; split_ifs <;> first | rfl | (exfalso; linarith)

theorem price_135 {c : ℝ} (h : 15 / 100 ≤ c) (h' : c < 40 / 100) : price c = 135 / 1000 := by
  unfold price; split_ifs <;> first | rfl | (exfalso; linarith)

theorem price_115 {c : ℝ} (h : 40 / 100 ≤ c) (h' : c < 69 / 100) : price c = 115 / 1000 := by
  unfold price; split_ifs <;> first | rfl | (exfalso; linarith)

theorem price_95 {c : ℝ} (h : 69 / 100 ≤ c) (h' : c < 101 / 100) : price c = 95 / 1000 := by
  unfold price; split_ifs <;> first | rfl | (exfalso; linarith)

theorem price_70 {c : ℝ} (h : 101 / 100 ≤ c) (h' : c < 156 / 100) : price c = 70 / 1000 := by
  unfold price; split_ifs <;> first | rfl | (exfalso; linarith)

theorem price_50 {c : ℝ} (h : 156 / 100 ≤ c) (h' : c < 210 / 100) : price c = 50 / 1000 := by
  unfold price; split_ifs <;> first | rfl | (exfalso; linarith)

theorem price_30 {c : ℝ} (h : 210 / 100 ≤ c) (h' : c < 310 / 100) : price c = 30 / 1000 := by
  unfold price; split_ifs <;> first | rfl | (exfalso; linarith)

theorem price_0 {c : ℝ} (h : 310 / 100 ≤ c) : price c = 0 := by
  unfold price; split_ifs <;> first | rfl | (exfalso; linarith)

theorem exists_cell {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 320 / 100) :
    ∃ q ∈ cells, (q.1 : ℝ) / 100 ≤ c ∧ c < (q.2.1 : ℝ) / 100 ∧
      price c = (q.2.2.1 : ℝ) / 1000 ∧ price (c - 1 / 10) = (q.2.2.2 : ℝ) / 1000 := by
  have key (lo hi t t' : ℕ) (hm : (lo, hi, t, t') ∈ cells) (hl : (lo : ℝ) / 100 ≤ c)
      (hh : c < (hi : ℝ) / 100) (e : price c = (t : ℝ) / 1000)
      (e' : price (c - 1 / 10) = (t' : ℝ) / 1000) : ∃ q ∈ cells, (q.1 : ℝ) / 100 ≤ c ∧
      c < (q.2.1 : ℝ) / 100 ∧ price c = (q.2.2.1 : ℝ) / 1000 ∧
      price (c - 1 / 10) = (q.2.2.2 : ℝ) / 1000 := ⟨_, hm, hl, hh, e, e'⟩
  by_cases h2 : c < 2 / 100
  · exact key 0 2 150 150 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_150 (by linarith)]; norm_num)
      (by rw [price_150 (by linarith)]; norm_num)
  by_cases h6 : c < 6 / 100
  · exact key 2 6 150 150 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_150 (by linarith)]; norm_num)
      (by rw [price_150 (by linarith)]; norm_num)
  by_cases h12 : c < 12 / 100
  · exact key 6 12 150 150 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_150 (by linarith)]; norm_num)
      (by rw [price_150 (by linarith)]; norm_num)
  by_cases h15 : c < 15 / 100
  · exact key 12 15 150 150 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_150 (by linarith)]; norm_num)
      (by rw [price_150 (by linarith)]; norm_num)
  by_cases h24 : c < 24 / 100
  · exact key 15 24 135 150 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_135 (by linarith) (by linarith)]; norm_num)
      (by rw [price_150 (by linarith)]; norm_num)
  by_cases h25 : c < 25 / 100
  · exact key 24 25 135 150 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_135 (by linarith) (by linarith)]; norm_num)
      (by rw [price_150 (by linarith)]; norm_num)
  by_cases h40 : c < 40 / 100
  · exact key 25 40 135 135 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_135 (by linarith) (by linarith)]; norm_num)
      (by rw [price_135 (by linarith) (by linarith)]; norm_num)
  by_cases h50 : c < 50 / 100
  · exact key 40 50 115 135 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_115 (by linarith) (by linarith)]; norm_num)
      (by rw [price_135 (by linarith) (by linarith)]; norm_num)
  by_cases h69 : c < 69 / 100
  · exact key 50 69 115 115 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_115 (by linarith) (by linarith)]; norm_num)
      (by rw [price_115 (by linarith) (by linarith)]; norm_num)
  by_cases h79 : c < 79 / 100
  · exact key 69 79 95 115 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_95 (by linarith) (by linarith)]; norm_num)
      (by rw [price_115 (by linarith) (by linarith)]; norm_num)
  by_cases h101 : c < 101 / 100
  · exact key 79 101 95 95 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_95 (by linarith) (by linarith)]; norm_num)
      (by rw [price_95 (by linarith) (by linarith)]; norm_num)
  by_cases h111 : c < 111 / 100
  · exact key 101 111 70 95 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_70 (by linarith) (by linarith)]; norm_num)
      (by rw [price_95 (by linarith) (by linarith)]; norm_num)
  by_cases h147 : c < 147 / 100
  · exact key 111 147 70 70 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_70 (by linarith) (by linarith)]; norm_num)
      (by rw [price_70 (by linarith) (by linarith)]; norm_num)
  by_cases h156 : c < 156 / 100
  · exact key 147 156 70 70 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_70 (by linarith) (by linarith)]; norm_num)
      (by rw [price_70 (by linarith) (by linarith)]; norm_num)
  by_cases h166 : c < 166 / 100
  · exact key 156 166 50 70 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_50 (by linarith) (by linarith)]; norm_num)
      (by rw [price_70 (by linarith) (by linarith)]; norm_num)
  by_cases h210 : c < 210 / 100
  · exact key 166 210 50 50 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_50 (by linarith) (by linarith)]; norm_num)
      (by rw [price_50 (by linarith) (by linarith)]; norm_num)
  by_cases h220 : c < 220 / 100
  · exact key 210 220 30 50 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_30 (by linarith) (by linarith)]; norm_num)
      (by rw [price_50 (by linarith) (by linarith)]; norm_num)
  by_cases h277 : c < 277 / 100
  · exact key 220 277 30 30 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_30 (by linarith) (by linarith)]; norm_num)
      (by rw [price_30 (by linarith) (by linarith)]; norm_num)
  by_cases h310 : c < 310 / 100
  · exact key 277 310 30 30 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_30 (by linarith) (by linarith)]; norm_num)
      (by rw [price_30 (by linarith) (by linarith)]; norm_num)
  by_cases h319 : c < 319 / 100
  · exact key 310 319 0 30 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_0 (by linarith)]; norm_num)
      (by rw [price_30 (by linarith) (by linarith)]; norm_num)
  by_cases h320 : c < 320 / 100
  · exact key 319 320 0 30 (by decide) (by push_cast; linarith) (by push_cast; linarith)
      (by rw [price_0 (by linarith)]; norm_num)
      (by rw [price_30 (by linarith) (by linarith)]; norm_num)
  exact absurd h1 h320

/-- Transfer from a cell to the real parameter. -/
theorem cell_bounds {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 320 / 100) :
    ∃ q ∈ cells, (∀ x : ℕ, 0 < x → ((rgain q x : ℚ) : ℝ) ≤ 1 / (c + x)) ∧
      (∀ s : ℕ, 0 < s → 1 / (c + s) ≤ ((rloss q s : ℚ) : ℝ)) ∧
      price c = ((rt q : ℚ) : ℝ) ∧ price (c - 1 / 10) = ((rt' q : ℚ) : ℝ) := by
  obtain ⟨q, hq, a, b, e, e'⟩ := exists_cell h0 h1
  refine ⟨q, hq, fun x hs => ?_, fun s hs => ?_, by rw [e]; simp [rt], by rw [e']; simp [rt']⟩
  · simp only [rgain]; push_cast
    have : (0 : ℝ) < x := Nat.cast_pos.2 hs
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · simp only [rloss]; push_cast
    have : (0 : ℝ) < s := Nat.cast_pos.2 hs
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem cast_direct (t : ℚ) (x : ℕ) : ((direct t x : ℚ) : ℝ) = direct (t : ℝ) x := by
  unfold direct; split_ifs <;> push_cast <;> rfl

theorem cast_switched (t : ℚ) (s x : ℕ) : ((switched t s x : ℚ) : ℝ) = switched (t : ℝ) s x := by
  unfold switched; split_ifs <;> push_cast <;> rfl

theorem cast_circuitCost (t : ℚ) (s a b : ℕ) :
    ((circuitCost t s a b : ℚ) : ℝ) = circuitCost (t : ℝ) s a b := by
  unfold circuitCost; split_ifs <;> push_cast <;> rfl

theorem cast_markGain (t : ℚ) (s a b : ℕ) :
    ((markGain t s a b : ℚ) : ℝ) = markGain (t : ℝ) s a b := by
  unfold markGain den markWeight; split_ifs <;> simp

/-- Two hits at a large parameter. -/
theorem two_large {c : ℝ} (h1 : 320 / 100 ≤ c) (h2 : c < 36) {s a b : ℕ} (hs : 3 ≤ s)
    (ha : a ≤ 9) (hb : b ≤ 9) :
    1 / 10000 ≤ 1 / (c + a) + 1 / (c + b) - 1 / (c + s) := by
  have ha' : (a : ℝ) ≤ 9 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 9 := by exact_mod_cast hb
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have ga : 1 / (c + 9) ≤ 1 / (c + a) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have gb : 1 / (c + 9) ≤ 1 / (c + b) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have l : 1 / (c + s) ≤ 1 / (c + 3) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have e : 1 / (c + 9) + 1 / (c + 9) - 1 / (c + 3) = (c - 3) / ((c + 9) * (c + 3)) := by
    have : c + 9 ≠ 0 := by positivity
    have : c + 3 ≠ 0 := by positivity
    field_simp; ring
  have f : 1 / 10000 ≤ (c - 3) / ((c + 9) * (c + 3)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

/-- Marks. -/
theorem mark_ok {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 36) {s a b : ℕ} (hs : 3 ≤ s)
    (h : PrimType s a b ∨ AuxType s a b) (ha : a ≤ 9) (hb : b ≤ 9) :
    1 / 10000 ≤ 1 / (c + a) + 1 / (c + b) - 1 / (c + s) + markGain (price c) s a b := by
  by_cases hc : c < 320 / 100
  · obtain ⟨q, hq, g, l, e, e'⟩ := cell_bounds h0 hc
    have t := all_test2 q hq s (by rcases h with h | h <;> have := h.1 <;> omega) hs a (by omega)
      (by rcases h with h | h <;> have := h.2.1 <;> omega) b (by omega)
      (by rcases h with h | h <;> have := h.2.2 <;> omega)
    have t' : 1 / 10000 ≤ rgain q a + rgain q b - rloss q s + markGain (rt q) s a b := by
      unfold test2 at t
      rcases h with h | h
      · simpa only [ite_eq_left h] using t
      · have hn : ¬ PrimType s a b := fun h' => by have := h.1; have := h'.1; omega
        simp only [ite_eq_right hn, ite_eq_left h] at t
        exact t.1
    have t'' : ((1 / 10000 : ℚ) : ℝ) ≤ ((rgain q a + rgain q b - rloss q s +
        markGain (rt q) s a b : ℚ) : ℝ) := Rat.cast_le.2 t'
    push_cast [cast_markGain] at t''
    rw [e]
    linarith [g a (by omega), g b (by omega), l s (by omega)]
  · push Not at hc
    rw [price_0 (by linarith)]
    have := two_large hc h1 hs ha hb
    simpa [markGain] using this

/-- Two hits of closed degree at least eight at closed degree five, only one of which pays. -/
theorem active_ok {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 36) {s a b : ℕ} (h : AuxType s a b)
    (ha : a ≤ 9) (hb : b ≤ 9) :
    1 / 10000 ≤ 1 / (c + a) + 1 / (c + b) - 1 / (c + s) -
      max (direct (price c) a) (direct (price c) b) := by
  obtain ⟨rfl, ha', hb'⟩ := h
  by_cases hc : c < 320 / 100
  · obtain ⟨q, hq, g, l, e, e'⟩ := cell_bounds h0 hc
    have t := all_test2 q hq 5 (by omega) (by omega) a (by omega) (by omega) b (by omega)
      (by omega)
    unfold test2 at t
    have hn : ¬ PrimType 5 a b := fun h' => by have := h'.1; omega
    have hy : AuxType 5 a b := ⟨rfl, ha', hb'⟩
    simp only [ite_eq_right hn, ite_eq_left hy] at t
    have t'' : ((1 / 10000 : ℚ) : ℝ) ≤ ((rgain q a + rgain q b - rloss q 5 -
        max (direct (rt q) a) (direct (rt q) b) : ℚ) : ℝ) := Rat.cast_le.2 t.2
    push_cast [cast_direct] at t''
    rw [e]
    have := l 5 (by omega)
    push_cast at this ⊢
    linarith [g a (by omega), g b (by omega)]
  · push Not at hc
    rw [price_0 (by linarith)]
    have := two_large hc h1 (by omega : 3 ≤ 5) ha hb
    simpa [direct] using this

/-- All other vertices with two hits. -/
theorem other_ok {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 36) {s a b : ℕ} (hs : 3 ≤ s) (hs' : s ≤ 9)
    (ha : 2 ≤ a) (ha' : a ≤ 9) (hb : 2 ≤ b) (hb' : b ≤ 9) (hp : ¬ PrimType s a b)
    (hx : ¬ AuxType s a b) :
    1 / 10000 ≤ 1 / (c + a) + 1 / (c + b) - 1 / (c + s) - direct (price c) a - direct (price c) b
      - switched (price (c - 1 / 10)) s a - switched (price (c - 1 / 10)) s b
      - circuitCost (price (c - 1 / 10)) s a b := by
  by_cases hc : c < 320 / 100
  · obtain ⟨q, hq, g, l, e, e'⟩ := cell_bounds h0 hc
    have t := all_test2 q hq s (by omega) hs a (by omega) ha b (by omega) hb
    unfold test2 at t
    simp only [ite_eq_right hp, ite_eq_right hx] at t
    have t'' := (Rat.cast_le (K := ℝ)).2 t
    push_cast [cast_direct, cast_switched, cast_circuitCost] at t''
    rw [e, e']
    linarith [g a (by omega), g b (by omega), l s (by omega)]
  · push Not at hc
    rw [price_0 (by linarith), price_0 (by linarith)]
    by_cases ht : CircuitType s a b
    · have hcc : circuitCost (0 : ℝ) s a b = 27 / 1200 := by
        rw [circuitCost, ite_eq_left ht]; norm_num
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
      have u1 : (a : ℝ) ≤ 5 := by exact_mod_cast t4
      have u2 : (b : ℝ) ≤ 5 := by exact_mod_cast t5
      have u3 : (5 : ℝ) ≤ s := by exact_mod_cast t1
      have ga : 1 / (c + 5) ≤ 1 / (c + a) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have gb : 1 / (c + 5) ≤ 1 / (c + b) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have l : 1 / (c + s) ≤ 1 / (c + 5) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have m : (1 : ℝ) / 41 ≤ 1 / (c + 5) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      rw [hcc]
      simp only [direct, switched, zero_div, mul_zero, ite_self]
      linarith
    · have := two_large hc h1 hs ha' hb'
      simp only [direct, switched, circuitCost, ht, zero_div, mul_zero, ite_self, if_false]
      linarith

/-- The net contribution of one hit when there are at least three. -/
theorem many_ok {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 36) {s x : ℕ} (hs : 4 ≤ s) (hx : 2 ≤ x)
    (hx' : x ≤ 9) :
    1 / 10000 ≤ 1 / (c + x) - direct (price c) x ∧
      1 / (c + s) + 2 / 10000 ≤ 3 * (1 / (c + x) - direct (price c) x) := by
  have hs' : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have ls : 1 / (c + s) ≤ 1 / (c + 4) := one_div_le_one_div_of_le (by linarith) (by linarith)
  by_cases hc : c < 320 / 100
  · obtain ⟨q, hq, g, l, e, e'⟩ := cell_bounds h0 hc
    obtain ⟨t1, t2⟩ := all_test3 q hq x (by omega) hx
    have t1' := (Rat.cast_le (K := ℝ)).2 t1
    have t2' := (Rat.cast_le (K := ℝ)).2 t2
    push_cast [cast_direct] at t1' t2'
    have l4 := l 4 (by omega)
    push_cast at l4
    rw [e]
    constructor <;> linarith [g x (by omega)]
  · push Not at hc
    have hx'' : (x : ℝ) ≤ 9 := by exact_mod_cast hx'
    have g : 1 / (c + 9) ≤ 1 / (c + x) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have m : (1 : ℝ) / 45 ≤ 1 / (c + 9) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have n : 1 / (c + 4) ≤ 2 * (1 / (c + 9)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [price_0 (by linarith)]
    simp only [direct, zero_div, ite_self, sub_zero]
    constructor <;> linarith

end FixedSize
