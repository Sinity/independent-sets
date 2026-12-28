import FixedNine.Marks

/-!
# Signed histories

`Hist i f` is the sum of the overlap terms of all ranks up to `i`, tested against `f` times powers of
minus the closed degree. For `f = 1` it is nonnegative, and increasing after division by `D ^ i`. The
defect of the comparison is `Hist k 1` plus an alternating sum of earlier terms whose total weight is
at most one. This gives the comparison for all ranks `k` with `(2 k + 1) D` below the order, up to a
term of the size of `√(2 k)`.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Cone

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The overlap term of rank `k`. -/
def SS (G : SimpleGraph V) (f : V → ℝ) (k : ℕ) : ℝ :=
  ∑ I ∈ ind G k, FreeVolume.signed G (fun _ => 1) f I

def Hist (G : SimpleGraph V) : ℕ → (V → ℝ) → ℝ
  | 0, f => SS G f 0
  | i + 1, f => SS G f (i + 1) + Hist G i (fun v => -(cd G v * f v))

section

variable (e : V → ℕ)

/-- Centre and first two hits. -/
def c2 (G : SimpleGraph V) (t : V × V × V) : ℝ :=
  if t.2.1 ∈ nb G t.1 ∧ t.2.2 ∈ nb G t.1 ∧ e t.2.1 < e t.2.2 then 1 else 0

/-- One more hit. -/
def c3 (G : SimpleGraph V) (t : (V × V × V) × V) : ℝ :=
  if t.1.2.1 ∈ nb G t.1.1 ∧ t.1.2.2 ∈ nb G t.1.1 ∧ e t.1.2.1 < e t.1.2.2 ∧ t.2 ∈ nb G t.1.1 ∧
    e t.1.2.2 < e t.2 then 1 else 0

def Bk (G : SimpleGraph V) (t : V × V × V) : Finset V :=
  (nb G t.1).filter fun a => e a < e t.2.2 ∧ a ≠ t.2.1

theorem c2_nonneg (t : V × V × V) : 0 ≤ c2 e G t := by unfold c2; split_ifs <;> norm_num
theorem c3_nonneg (t : (V × V × V) × V) : 0 ≤ c3 e G t := by unfold c3; split_ifs <;> norm_num

def M2 (G : SimpleGraph V) (D : ℕ) (t : V × V × V) : ℕ → ℝ :=
  mk G D univ {t.2.1, t.2.2} (Bk e G t)

def M3 (G : SimpleGraph V) (D : ℕ) (t : (V × V × V) × V) : ℕ → ℝ :=
  mk G D univ {t.1.2.1, t.1.2.2, t.2} (Bk e G t.1)

variable (he : Function.Injective e)
include he

/-- The overlap at one set, by the first two hits and the later ones. -/
theorem signed_split (f : V → ℝ) (I : Finset V) : FreeVolume.signed G (fun _ => 1) f I =
    (∑ t, (c2 e G t * (f t.2.1 + f t.2.2 - f t.1)) *
      if I ⊆ univ ∧ {t.2.1, t.2.2} ⊆ I ∧ Disjoint I (Bk e G t) then (1 : ℝ) else 0) +
    ∑ t, (c3 e G t * f t.2) *
      if I ⊆ univ ∧ {t.1.2.1, t.1.2.2, t.2} ⊆ I ∧ Disjoint I (Bk e G t.1) then (1 : ℝ) else 0 := by
  rw [Fintype.sum_prod_type (f := fun t : (V × V × V) × V => _), ← sum_add_distrib,
    Fintype.sum_prod_type, FreeVolume.signed]
  refine sum_congr rfl fun z _ => ?_
  rw [one_mul]
  change (if 2 ≤ (I ∩ nb G z).card then (∑ a ∈ I ∩ nb G z, f a) - f z else 0) = _
  rw [← two_sum e he (I ∩ nb G z) f (f z), Fintype.sum_prod_type]
  refine Eq.trans (pair_ind (N := nb G z) (I := I) rfl (fun i j => f i + f j - f z +
    ∑ a ∈ I ∩ nb G z, if e j < e a then f a else 0)
    (fun i j => e i < e j ∧ ∀ a ∈ I ∩ nb G z, e a < e j → a = i)).symm ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have dis : Disjoint I (Bk e G (z, i, j)) ↔ ∀ a ∈ I ∩ nb G z, e a < e j → a = i := by
    rw [disjoint_left]
    constructor
    · intro h a ha h1
      obtain ⟨h2, h3⟩ := mem_inter.1 ha
      by_contra hne
      exact h h2 (mem_filter.2 ⟨h3, h1, hne⟩)
    · intro h a ha hb
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hb
      exact h3 (h a (mem_inter.2 ⟨ha, h1⟩) h2)
  by_cases h : i ∈ nb G z ∧ j ∈ nb G z ∧ i ∈ I ∧ j ∈ I ∧
      (e i < e j ∧ ∀ a ∈ I ∩ nb G z, e a < e j → a = i)
  · rw [ite_eq_left h]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have a1 : c2 e G (z, i, j) = 1 := ite_eq_left ⟨h1, h2, h5⟩
    rw [a1, one_mul, ite_eq_left (c := I ⊆ univ ∧ ({i, j} : Finset V) ⊆ I ∧ _)
      ⟨subset_univ _, insert_subset h3 (singleton_subset_iff.2 h4), dis.2 h6⟩, mul_one]
    congr 1
    rw [← sum_subset (subset_univ (I ∩ nb G z))]
    · refine sum_congr rfl fun a ha => ?_
      obtain ⟨h7, h8⟩ := mem_inter.1 ha
      have sub : ({i, j, a} : Finset V) ⊆ I :=
        insert_subset h3 (insert_subset h4 (singleton_subset_iff.2 h7))
      rw [ite_eq_left (c := I ⊆ univ ∧ ({i, j, a} : Finset V) ⊆ I ∧ _)
        ⟨subset_univ _, sub, dis.2 h6⟩, mul_one]
      unfold c3
      split_ifs with h9 h10 h10
      · rw [one_mul]
      · exact absurd ⟨h1, h2, h5, h8, h9⟩ h10
      · exact absurd h10.2.2.2.2 h9
      · rw [zero_mul]
    · intro a _ ha
      by_cases h7 : a ∈ I
      · have : c3 e G ((z, i, j), a) = 0 := ite_eq_right fun h =>
          ha (mem_inter.2 ⟨h7, h.2.2.2.1⟩)
        rw [this, zero_mul, zero_mul]
      · rw [ite_eq_right fun h => h7 (h.2.1 (by simp)), mul_zero]
  · rw [ite_eq_right h]
    have no : c2 e G (z, i, j) = 0 ∨ ¬ ({i, j} ⊆ I ∧ Disjoint I (Bk e G (z, i, j))) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      have h1' : i ∈ nb G z ∧ j ∈ nb G z ∧ e i < e j := by
        by_contra hn; exact h1 (ite_eq_right hn)
      exact h ⟨h1'.1, h1'.2.1, h2 (by simp), h2 (by simp), h1'.2.2, dis.1 h3⟩
    symm
    rcases no with no | no
    · have no3 : ∀ a, c3 e G ((z, i, j), a) = 0 := fun a => ite_eq_right fun h => by
        have : c2 e G (z, i, j) = 1 := ite_eq_left ⟨h.1, h.2.1, h.2.2.1⟩
        rw [this] at no; exact one_ne_zero no
      simp only [no, no3, zero_mul, sum_const_zero, add_zero]
    · rw [ite_eq_right fun h => no h.2, mul_zero, zero_add]
      refine sum_eq_zero fun a _ => ?_
      have sub : ({i, j} : Finset V) ⊆ {i, j, a} := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx ⊢; tauto
      rw [ite_eq_right fun h => no ⟨sub.trans h.2.1, h.2.2⟩, mul_zero]

theorem SS_split {D : ℕ} (hD0 : 0 < D) (f : V → ℝ) (k : ℕ) : SS G f k = (D : ℝ) ^ k *
    ((∑ t, (c2 e G t * (f t.2.1 + f t.2.2 - f t.1)) * M2 e G D t k) +
      ∑ t, (c3 e G t * f t.2) * M3 e G D t k) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  unfold M2 M3
  rw [sum_mk D univ _ (fun t : V × V × V => {t.2.1, t.2.2}) (Bk e G),
    sum_mk D univ _ (fun t : (V × V × V) × V => {t.1.2.1, t.1.2.2, t.2}) (fun t => Bk e G t.1),
    ← add_div, ← sum_add_distrib, mul_div_cancel₀ _ (by positivity), SS]
  exact sum_congr rfl fun I _ => signed_split e he f I

theorem Hist_split {D : ℕ} (hD0 : 0 < D) (i : ℕ) : ∀ f : V → ℝ, Hist G i f = (D : ℝ) ^ i *
    ((∑ t, c2 e G t * (f t.2.1 * dv (cd G t.2.1 / D) (M2 e G D t) i +
        f t.2.2 * dv (cd G t.2.2 / D) (M2 e G D t) i - f t.1 * dv (cd G t.1 / D) (M2 e G D t) i)) +
      ∑ t, c3 e G t * (f t.2 * dv (cd G t.2 / D) (M3 e G D t) i)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  induction i with
  | zero =>
    intro f
    rw [Hist, SS_split e he hD0]
    simp only [dv]
    congr 2 <;> exact sum_congr rfl fun t _ => by ring
  | succ i ih =>
    intro f
    rw [Hist, ih, SS_split e he hD0, pow_succ, mul_assoc, mul_assoc, ← mul_add]
    congr 1
    rw [mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum, add_add_add_comm, ← sum_add_distrib,
      ← sum_add_distrib]
    congr 1 <;> refine sum_congr rfl fun t _ => ?_ <;> simp only [dv] <;> field_simp <;> ring

/-- The histories of the constant function are nonnegative and increasing. -/
theorem Hist_up {D k : ℕ} (hD0 : 0 < D) (hD : ∀ v, cd G v ≤ D)
    (h1 : 2 * (k : ℝ) + 2 ≤ (Fintype.card V : ℝ) / D)
    (h2 : (Fintype.card V : ℝ) / D - 1 ≤ ((Fintype.card V : ℝ) / D - 2 * k - 1) ^ 2) :
    Up k (fun i => Hist G i (fun _ => 1) / (D : ℝ) ^ i) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  have r0 : ∀ v, 0 ≤ (cd G v : ℝ) / D := fun v => by positivity
  have r1 : ∀ v, (cd G v : ℝ) / D ≤ 1 := fun v => by
    rw [div_le_one hD']; exact_mod_cast hD v
  have eq : (fun i => Hist G i (fun _ => 1) / (D : ℝ) ^ i) = fun i =>
      (∑ t, c2 e G t * (dv (cd G t.2.1 / D) (M2 e G D t) i +
        dv (cd G t.2.2 / D) (M2 e G D t) i - dv (cd G t.1 / D) (M2 e G D t) i)) +
      ∑ t, c3 e G t * dv (cd G t.2 / D) (M3 e G D t) i := by
    funext i
    rw [Hist_split e he hD0, mul_div_cancel_left₀ _ (by positivity)]
    simp only [one_mul]
  have cone (z : V) (S B : Finset V) (hB : B ⊆ nb G z) (m : ℕ) :
      Cn m ((Fintype.card V : ℝ) / D - cd G z / D) (mk G D univ S B) := by
    refine (mk_cn hD0 hD (ind_cn e he hD0 hD m) univ S B).lower ?_
    rw [card_univ, sub_div]
    have : (B.card : ℝ) ≤ cd G z := by exact_mod_cast card_le_card hB
    have := div_le_div_of_nonneg_right this hD'.le
    linarith
  have smul {c : ℝ} (hc : 0 ≤ c) {A : ℕ → ℝ} (hA : Up k A) : Up k (fun i => c * A i) :=
    ⟨mul_nonneg hc hA.1, fun i hi => mul_le_mul_of_nonneg_left (hA.2 i hi) hc⟩
  rw [eq]
  refine Up.add (Up.sum _ _ fun t _ => ?_) (Up.sum _ _ fun t _ => ?_)
  · exact smul (c2_nonneg e t) (triple_up (r0 t.1) (r1 t.1) (r1 _) (r1 _)
      (cone t.1 _ _ (filter_subset _ _)) h1 h2)
  · refine smul (c3_nonneg e t) (Cn.up (W := (Fintype.card V : ℝ) / D) (fun m => ?_) (by linarith))
    exact ((cone t.1.1 _ _ (filter_subset _ _) m).div (r1 t.2)).lower (by linarith [r1 t.1.1])

end

/-! ### The benchmark weights -/

section matched

variable {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
include h

/-- `x ↦ x [t ^ l] B / (1 + x t)` is increasing. -/
theorem quot_mono (l : ℕ) {u v : V} (huv : cd G u ≤ cd G v) :
    (cd G u : ℝ) * quot s (cd G u) l ≤ cd G v * quot s (cd G v) l := by
  obtain ⟨i, hi⟩ := h.exists_index u
  obtain ⟨j, hj⟩ := h.exists_index v
  by_cases hij : i = j
  · rw [← hi, ← hj, hij]
  rw [← hi, ← hj, quot_eq, quot_eq]
  rw [← hi, ← hj] at huv
  have huv' : (s i : ℝ) ≤ s j := by exact_mod_cast huv
  cases l with
  | zero => simpa using huv'
  | succ l =>
    have a := esym_erase (fun j => (s j : ℝ)) (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩ :
      j ∈ univ.erase i) l
    have b := esym_erase (fun j => (s j : ℝ)) (mem_erase.2 ⟨hij, mem_univ i⟩ : i ∈ univ.erase j) l
    rw [erase_right_comm] at b
    have p := esym_nonneg (s := fun j => (s j : ℝ)) (T := (univ.erase i).erase j)
      (fun _ _ => Nat.cast_nonneg _) (l + 1)
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ s j - s i) p
    rw [a, b]
    linarith

/-- A function that changes sign once and is centred for one rank has nonnegative average for the
previous rank. -/
theorem centred {l : ℕ} (hb : 0 < bk s (l + 2)) {g : V → ℝ}
    (hg : ∀ u v, cd G u ≤ cd G v → 0 ≤ g u → 0 ≤ g v)
    (h0 : ∑ u, g u * quot s (cd G u) (l + 1) = 0) :
    0 ≤ ∑ u, g u * (cd G u * quot s (cd G u) l) := by
  set a : V → ℝ := fun u => quot s (cd G u) (l + 1) with ha
  set b : V → ℝ := fun u => cd G u * quot s (cd G u) l with hbdef
  have a0 : ∀ u, 0 ≤ a u := fun u => h.quot_nonneg u _
  have b0 : ∀ u, 0 ≤ b u := fun u => mul_nonneg (Nat.cast_nonneg _) (h.quot_nonneg u _)
  have cr : ∀ u v, g u < 0 → 0 ≤ g v → b u * a v ≤ b v * a u := by
    intro u v hu hv
    have huv : cd G u ≤ cd G v := by
      by_contra hn
      exact absurd (hg v u (by omega) hv) (not_le.2 hu)
    have m := quot_mono h l huv
    have e : ∀ w, a w = bk s (l + 1) - b w := fun w => rfl
    have := mul_le_mul_of_nonneg_right m (h.bk_nonneg (l + 1))
    rw [e, e]
    change b u * bk s (l + 1) ≤ b v * bk s (l + 1) at this
    linarith
  set N := univ.filter (fun u => g u < 0) with hN
  have sp (f : V → ℝ) : ∑ u, f u = ∑ u ∈ N, f u + ∑ u ∈ univ.filter (fun u => ¬ g u < 0), f u :=
    (sum_filter_add_sum_filter_not univ (fun u => g u < 0) f).symm
  set P := univ.filter (fun u => ¬ g u < 0) with hP
  have hNm : ∀ u ∈ N, g u < 0 := fun u hu => (mem_filter.1 hu).2
  have hPm : ∀ u ∈ P, 0 ≤ g u := fun u hu => not_lt.1 (mem_filter.1 hu).2
  rw [sp] at h0 ⊢
  set X := ∑ u ∈ P, g u * a u with hX
  have X0 : 0 ≤ X := sum_nonneg fun u hu => mul_nonneg (hPm u hu) (a0 u)
  have Y0 : 0 ≤ ∑ u ∈ P, g u * b u := sum_nonneg fun u hu => mul_nonneg (hPm u hu) (b0 u)
  have hNX : ∑ u ∈ N, g u * a u = -X := by linarith
  rcases X0.eq_or_lt with hx | hx
  · -- all weight sits where `g` vanishes
    have tot : 0 < ∑ u, a u := by
      have e2 := h.quot_sum (l + 1)
      rw [ha, e2]; push_cast; positivity
    have aN : ∀ u ∈ N, a u = 0 := by
      intro u hu
      have : ∀ w ∈ N, g w * a w = 0 := by
        have hn : ∀ w ∈ N, 0 ≤ -(g w * a w) := fun w hw => by
          have := mul_nonneg (neg_nonneg.2 (hNm w hw).le) (a0 w); linarith
        have hs : ∑ w ∈ N, -(g w * a w) = 0 := by rw [sum_neg_distrib, hNX, ← hx]; simp
        intro w hw
        have := (sum_eq_zero_iff_of_nonneg hn).1 hs w hw
        linarith
      exact (mul_eq_zero.1 (this u hu)).resolve_left (hNm u hu).ne
    obtain ⟨w, _, hw⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : V => (0 : ℝ)) (g := a)
      (by simpa using tot)
    have hwP : 0 ≤ g w := by
      by_contra hn
      exact hw.ne' (aN w (mem_filter.2 ⟨mem_univ _, not_le.1 hn⟩))
    have bN : ∀ u ∈ N, b u = 0 := by
      intro u hu
      have := cr u w (hNm u hu) hwP
      rw [aN u hu, mul_zero] at this
      by_contra hne
      exact absurd this (not_le.2 (mul_pos (lt_of_le_of_ne (b0 u) (Ne.symm hne)) hw))
    have : ∑ u ∈ N, g u * b u = 0 := sum_eq_zero fun u hu => by rw [bN u hu, mul_zero]
    linarith
  · have dbl : (∑ u ∈ N, -g u * b u) * X ≤ (∑ v ∈ P, g v * b v) * X := by
      have e : X = ∑ u ∈ N, -g u * a u := by
        have : ∑ u ∈ N, -g u * a u = -∑ u ∈ N, g u * a u := by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by ring
        rw [this, hNX]; ring
      conv_rhs => rw [e, sum_mul_sum, sum_comm]
      rw [hX, sum_mul_sum]
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      have := mul_le_mul_of_nonneg_left (cr u v (hNm u hu) (hPm v hv))
        (mul_nonneg (neg_nonneg.2 (hNm u hu).le) (hPm v hv))
      linarith
    have := le_of_mul_le_mul_right dbl hx
    have e : ∑ u ∈ N, -g u * b u = -∑ u ∈ N, g u * b u := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun u _ => by ring
    linarith

/-- The defects against a function with one change of sign. -/
theorem hist_lower {D K : ℕ} (hD0 : 0 < D) (hD : ∀ v, cd G v ≤ D) (_hK : 0 < bk s K) {M : ℝ}
    (hM : ∀ i < K, 0 ≤ Hist G i (fun _ => 1) ∧ Hist G i (fun _ => 1) ≤ M * (D : ℝ) ^ i)
    (hM0 : 0 ≤ M) (hKi : K ≤ Fintype.card ι) (l : ℕ) : l ≤ K → ∀ (j : ℕ) (g : ℝ → ℝ) (σ : ℝ),
      (σ = 1 ∨ σ = -1) →
      (∀ x y : ℝ, 0 < x → x ≤ y → g x * y ^ j ≤ g y * x ^ j) → 0 ≤ g D →
      (∀ i, l = i + 1 → 0 ≤ ∑ u, g (cd G u) * (cd G u * quot s (cd G u) i)) →
      Hist G l (fun v => σ * g (cd G v)) - g D * (D : ℝ) ^ l * M ≤
        ∑ v, σ * g (cd G v) * defect h l v := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  have lin (i : ℕ) : ∀ (f f' : V → ℝ), Hist G i (fun v => f v + f' v) = Hist G i f + Hist G i f' := by
    induction i with
    | zero =>
      intro f f'
      simp only [Hist, SS]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun I _ => ?_
      unfold FreeVolume.signed
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> simp only [sum_add_distrib] <;> ring
    | succ i ih =>
      intro f f'
      have e : SS G (fun v => f v + f' v) (i + 1) = SS G f (i + 1) + SS G f' (i + 1) := by
        simp only [SS]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun I _ => ?_
        unfold FreeVolume.signed
        rw [← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        split_ifs <;> simp only [sum_add_distrib] <;> ring
      simp only [Hist]
      have e2 : (fun v => -((cd G v : ℝ) * (f v + f' v))) =
          fun v => -((cd G v : ℝ) * f v) + -((cd G v : ℝ) * f' v) := funext fun v => by ring
      rw [e, e2, ih]; ring
  have scal (i : ℕ) (c : ℝ) : ∀ (f : V → ℝ), Hist G i (fun v => c * f v) = c * Hist G i f := by
    have e : ∀ (f : V → ℝ) k, SS G (fun v => c * f v) k = c * SS G f k := by
      intro f k
      simp only [SS]
      rw [mul_sum]
      refine sum_congr rfl fun I _ => ?_
      unfold FreeVolume.signed
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [← mul_sum]; ring
      · ring
    induction i with
    | zero => exact fun f => e f 0
    | succ i ih =>
      intro f
      simp only [Hist]
      have e2 : (fun v => -((cd G v : ℝ) * (c * f v))) = fun v => c * -((cd G v : ℝ) * f v) :=
        funext fun v => by ring
      rw [e, e2, ih]; ring
  induction l with
  | zero =>
    intro _ j g σ _ _ gD _
    have z : ∑ v, σ * g (cd G v) * defect h 0 v = 0 :=
      sum_eq_zero fun v _ => by rw [h.defect_zero, mul_zero]
    have z' : Hist G 0 (fun v => σ * g (cd G v)) = 0 := by
      simp only [Hist, SS]
      refine sum_eq_zero fun I hI => sum_eq_zero fun u _ => ?_
      have hc := (mem_ind.1 hI).2
      have : (FreeVolume.hits G I u).card ≤ 0 := hc ▸ card_le_card (inter_subset_left)
      rw [ite_eq_right (by omega), mul_zero]
    rw [z, z']
    have := mul_nonneg (mul_nonneg gD (pow_nonneg hD'.le 0)) hM0
    linarith
  | succ l ih =>
    intro hl j g σ hσ hg gD hav
    have p1 := h.bk_pos (k := l) (by omega)
    have p2 := h.bk_pos (k := l + 1) (by omega)
    have pt : (0 : ℝ) < (l + 1) * bk s (l + 1) := by positivity
    rw [h.defect_step p1 p2]
    set d := (∑ u, g (cd G u) * (cd G u * quot s (cd G u) l)) / ((l + 1) * bk s (l + 1)) with hd
    have d0 : 0 ≤ d := div_nonneg (hav l rfl) pt.le
    have avg : (∑ u, σ * g (cd G u) * (cd G u * quot s (cd G u) l)) / ((l + 1) * bk s (l + 1)) =
        σ * d := by
      rw [hd, ← mul_div_assoc, mul_sum]
      congr 1
      exact sum_congr rfl fun u _ => by ring
    rw [avg]
    have cen : ∑ u, ((cd G u : ℝ) * g (cd G u) - d) * quot s (cd G u) l = 0 := by
      have e1 : ∑ u, ((cd G u : ℝ) * g (cd G u) - d) * quot s (cd G u) l =
          ∑ u, g (cd G u) * (cd G u * quot s (cd G u) l) - d * ∑ u, quot s (cd G u) l := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun u _ => by ring
      rw [e1, h.quot_sum, hd]
      field_simp; ring
    have shape : ∀ x y : ℝ, 0 < x → x ≤ y →
        (x * g x - d) * y ^ (j + 1) ≤ (y * g y - d) * x ^ (j + 1) := by
      intro x y hx hxy
      have a := mul_le_mul_of_nonneg_left (hg x y hx hxy) (mul_nonneg hx.le (hx.le.trans hxy))
      have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy (j + 1)) d0
      rw [pow_succ, pow_succ] at b ⊢
      linarith
    have sign : ∀ x y : ℝ, 0 < x → x ≤ y → 0 ≤ x * g x - d → 0 ≤ y * g y - d := by
      intro x y hx hxy h0
      have := (mul_nonneg h0 (pow_nonneg (hx.le.trans hxy) _)).trans (shape x y hx hxy)
      exact nonneg_of_mul_nonneg_left this (pow_pos hx _)
    have cp : ∀ u : V, (0 : ℝ) < cd G u := fun u => Nat.cast_pos.2 (cd_pos u)
    have top : 0 ≤ (D : ℝ) * g D - d := by
      by_contra hn
      have neg : ∀ u : V, (cd G u : ℝ) * g (cd G u) - d < 0 := fun u => by
        by_contra h'
        exact hn (sign _ _ (cp u) (by exact_mod_cast hD u) (not_lt.1 h'))
      have tot : 0 < ∑ u, quot s (cd G u) l := by rw [h.quot_sum]; exact pt
      obtain ⟨w, _, hw⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : V => (0 : ℝ))
        (g := fun u => quot s (cd G u) l) (by simpa using tot)
      have : ∑ u, ((cd G u : ℝ) * g (cd G u) - d) * quot s (cd G u) l < ∑ _u : V, (0 : ℝ) :=
        sum_lt_sum (fun u _ => mul_nonpos_of_nonpos_of_nonneg (neg u).le (h.quot_nonneg u l))
          ⟨w, mem_univ _, mul_neg_of_neg_of_pos (neg w) hw⟩
      rw [cen] at this
      simp at this
    have next := ih (by omega) (j + 1) (fun x => x * g x - d) (-σ)
      (by rcases hσ with rfl | rfl <;> simp) shape top (by
        rintro i rfl
        exact centred h p2 (g := fun u => (cd G u : ℝ) * g (cd G u) - d)
          (fun u v huv => sign _ _ (cp u) (by exact_mod_cast huv)) cen)
    have e1 : ∑ v, (σ * d - cd G v * (σ * g (cd G v))) * defect h l v =
        ∑ v, -σ * (cd G v * g (cd G v) - d) * defect h l v := sum_congr rfl fun v _ => by ring
    have e2 : S G (fun _ => 1) (fun I => I.card = l + 1) (FreeVolume.signed G (fun _ => 1)
        fun v => σ * g (cd G v)) = SS G (fun v => σ * g (cd G v)) (l + 1) := S_ind _ _
    have e3 : Hist G l (fun v => -σ * (cd G v * g (cd G v) - d)) =
        Hist G l (fun v => -(cd G v * (σ * g (cd G v)))) + σ * d * Hist G l (fun _ => 1) := by
      rw [← scal, ← lin]
      congr 1; funext v; ring
    obtain ⟨m1, m2⟩ := hM l (by omega)
    have bd : -(d * (M * (D : ℝ) ^ l)) ≤ σ * d * Hist G l (fun _ => 1) := by
      have q1 := mul_le_mul_of_nonneg_left m2 d0
      have q2 := mul_nonneg d0 m1
      rcases hσ with rfl | rfl <;> linarith
    rw [e1, e2]
    simp only [Hist]
    rw [e3] at next
    have e4 : (D : ℝ) * g D - d = D * g D - d := rfl
    have e5 : g D * (D : ℝ) ^ (l + 1) * M = (D * g D - d) * (D : ℝ) ^ l * M + d * (M * D ^ l) := by
      rw [pow_succ]; ring
    rw [e5]
    linarith

/-- **Low ranks.** The comparison holds at rank `k` if `W = n / D` satisfies `2 k + 2 ≤ W` and
`W - 1 ≤ (W - 2 k - 1) ^ 2`. -/
theorem low_rank_two {D k : ℕ} (hD0 : 0 < D) (hD : ∀ v, cd G v ≤ D)
    (h1 : 2 * (k : ℝ) + 2 ≤ (Fintype.card V : ℝ) / D)
    (h2 : (Fintype.card V : ℝ) / D - 1 ≤ ((Fintype.card V : ℝ) / D - 2 * k - 1) ^ 2) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  by_cases hm : k ≤ Fintype.card ι
  swap
  · have z : bk s (k + 1) = 0 := esym_eq_zero (by rw [card_univ]; omega)
    rw [z, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (h.bk_nonneg k)
  have pk := h.bk_pos hm
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  have up := Hist_up (G := G) (fun v => (Fintype.equivFin V v : ℕ))
    (fun a b hab => (Fintype.equivFin V).injective (Fin.ext hab)) hD0 hD h1 h2
  set M := Hist G k (fun _ => 1) / (D : ℝ) ^ k with hM
  have low := hist_lower h hD0 hD pk (M := M) (fun i hi => by
    obtain ⟨a, b⟩ := up.le hi.le
    have p : (0 : ℝ) < (D : ℝ) ^ i := by positivity
    exact ⟨by simpa using (div_nonneg_iff.1 a).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 p),
      (div_le_iff₀ p).1 b⟩) (up.le le_rfl).1 hm k le_rfl 0 (fun _ => 1) 1 (Or.inl rfl)
      (fun x y _ _ => by simp) zero_le_one (fun i _ => by
        simp only [one_mul]
        exact sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _) (h.quot_nonneg u i))
  simp only [mul_one, one_mul] at low
  have e : (D : ℝ) ^ k * M = Hist G k (fun _ => 1) := by rw [hM]; field_simp
  rw [e, sub_self, h.defect_sum pk] at low
  have := nonneg_of_mul_nonneg_right low (by positivity : (0 : ℝ) < k + 1)
  rw [sub_nonneg, div_le_iff₀ pk] at this
  exact this

end matched

end FixedSize.Cone
