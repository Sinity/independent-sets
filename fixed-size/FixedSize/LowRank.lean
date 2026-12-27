import FixedSize.Bench
import FixedSize.Overlap

/-!
# Divisible graphs and small ranks
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The number of independent sets with `k` vertices. -/
def indCount (k : ℕ) : ℕ := (ind G k).card

/-- `s` lists the sizes of the complete graphs of the benchmark: the number of vertices of closed
degree `i` is `i` times the number of entries equal to `i`. -/
structure Matches {ι : Type*} [Fintype ι] (s : ι → ℕ) : Prop where
  pos : ∀ j, 0 < s j
  count : ∀ i, (univ.filter fun v => cd G v = i).card = i * (univ.filter fun j => s j = i).card

/-- The benchmark counts. -/
def bk {ι : Type*} [Fintype ι] (s : ι → ℕ) (k : ℕ) : ℝ := esym (fun j => (s j : ℝ)) univ k

variable {G}

/-- Sums over ranks as sums over `ind`. -/
theorem S_ind (k : ℕ) (f : Finset V → ℝ) :
    S G (fun _ => 1) (fun I => I.card = k) f = ∑ I ∈ ind G k, f I := by
  rw [S]
  refine sum_congr ?_ fun I _ => by simp [wt]
  ext I; simp [ind]

theorem coeff_ind (k : ℕ) : FreeVolume.coeff G (fun _ => 1) k = indCount G k := by
  rw [FreeVolume.coeff, S_ind]; simp [indCount]

theorem sN_one (v : V) : sN G (fun _ => 1) v = cd G v := by simp [sN, cd]

/-- `∑_I ∑_v (r_v - 1)⁺`. -/
def excs (G : SimpleGraph V) (k : ℕ) : ℝ := FreeVolume.excess G (fun _ => 1) k

theorem cd_pos (v : V) : 0 < cd G v := by rw [cd_eq]; omega

section matched

variable {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
include h

theorem Matches.sum_eq (φ : ℕ → ℝ) : ∑ v, φ (cd G v) = ∑ j, s j * φ (s j) := by
  set M := (univ : Finset V).sup (cd G) + (univ : Finset ι).sup s + 1 with hM
  have h1 : ∀ v ∈ (univ : Finset V), cd G v ∈ range M := fun v hv => by
    have := le_sup (f := cd G) hv
    exact mem_range.2 (by omega)
  have h2 : ∀ j ∈ (univ : Finset ι), s j ∈ range M := fun j hj => by
    have := le_sup (f := s) hj
    exact mem_range.2 (by omega)
  rw [← sum_fiberwise_of_maps_to h1, ← sum_fiberwise_of_maps_to h2]
  refine sum_congr rfl fun i _ => ?_
  have a1 : ∑ v ∈ univ with cd G v = i, φ (cd G v) =
      (univ.filter fun v => cd G v = i).card * φ i := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]
  have a2 : ∑ j ∈ univ with s j = i, (s j : ℝ) * φ (s j) =
      (univ.filter fun j => s j = i).card * (i * φ i) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
  rw [a1, a2, h.count i]
  push_cast
  ring

theorem Matches.exists_index (v : V) : ∃ j, s j = cd G v := by
  have h1 : 0 < (univ.filter fun w => cd G w = cd G v).card :=
    card_pos.2 ⟨v, by simp⟩
  rw [h.count] at h1
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_mul_pos_left h1)
  exact ⟨j, (mem_filter.1 hj).2⟩

theorem Matches.size_le {D : ℕ} (hD : ∀ v, cd G v ≤ D) (j : ι) : s j ≤ D := by
  have h1 : 0 < s j * (univ.filter fun i => s i = s j).card :=
    Nat.mul_pos (h.pos j) (card_pos.2 ⟨j, by simp⟩)
  rw [← h.count] at h1
  obtain ⟨v, hv⟩ := card_pos.1 h1
  exact (mem_filter.1 hv).2 ▸ hD v

theorem Matches.card_eq : (Fintype.card V : ℝ) = ∑ j, (s j : ℝ) := by
  have := h.sum_eq (fun _ => 1)
  simpa using this

theorem Matches.card_le {D : ℕ} (hD : ∀ v, cd G v ≤ D) :
    Fintype.card V ≤ D * Fintype.card ι := by
  have : (Fintype.card V : ℝ) ≤ D * Fintype.card ι := by
    rw [h.card_eq]
    calc ∑ j, (s j : ℝ) ≤ ∑ _j : ι, (D : ℝ) :=
          sum_le_sum fun j _ => by exact_mod_cast h.size_le hD j
      _ = _ := by simp [mul_comm]
  exact_mod_cast this

theorem Matches.bk_nonneg (k : ℕ) : 0 ≤ bk s k := esym_nonneg (fun _ _ => Nat.cast_nonneg _) k

theorem Matches.bk_pos {k : ℕ} (hk : k ≤ Fintype.card ι) : 0 < bk s k :=
  esym_pos (fun j _ => Nat.cast_pos.2 (h.pos j)) hk

end matched

/-- The coefficients of `B(t) / (1 + x t)`. -/
def quot {ι : Type*} [Fintype ι] (s : ι → ℕ) (x : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => bk s (k + 1) - x * quot s x k

theorem quot_eq {ι : Type*} [Fintype ι] (s : ι → ℕ) (j : ι) (k : ℕ) :
    quot s (s j) k = esym (fun j => (s j : ℝ)) (univ.erase j) k := by
  induction k with
  | zero => simp [quot]
  | succ k ih =>
    rw [quot, ih, bk, esym_erase (fun j => (s j : ℝ)) (mem_univ j) k]; ring

section matched

variable {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
include h

theorem Matches.quot_nonneg (v : V) (k : ℕ) : 0 ≤ quot s (cd G v) k := by
  obtain ⟨j, hj⟩ := h.exists_index v
  rw [← hj, quot_eq]
  exact esym_nonneg (fun _ _ => Nat.cast_nonneg _) k

theorem Matches.quot_sum (k : ℕ) : ∑ v, quot s (cd G v) k = (k + 1) * bk s (k + 1) := by
  rw [h.sum_eq (fun x => quot s x k), bk, esym_deriv]
  exact sum_congr rfl fun j _ => by rw [quot_eq]

end matched

/-- The number of independent `k`-sets for which `v` is available. -/
def av (G : SimpleGraph V) (k : ℕ) (v : V) : ℝ := FreeVolume.avoiding G (fun _ => 1) k v

theorem av_sum (k : ℕ) : ∑ v, av G k v = (k + 1) * (indCount G (k + 1) : ℝ) := by
  rw [← coeff_ind, ← FreeVolume.extensions]
  have := FreeVolume.test_free G (fun _ => 1) k (fun _ => 1)
  simp only [one_mul] at this
  exact this.symm

theorem signed_lower {f : V → ℝ} {α β : ℝ} (hf : ∀ v, -α ≤ f v ∧ f v ≤ β) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (I : Finset V) :
    -(2 * (α + β)) * FreeVolume.overlap G (fun _ => 1) I ≤
      FreeVolume.signed G (fun _ => 1) f I := by
  rw [FreeVolume.overlap, FreeVolume.signed, mul_sum]
  refine sum_le_sum fun u _ => ?_
  simp only [one_mul]
  split_ifs with h2
  · set r := (FreeVolume.hits G I u).card with hr
    have h1 : -(r * α) ≤ ∑ a ∈ FreeVolume.hits G I u, f a := by
      have := card_nsmul_le_sum (FreeVolume.hits G I u) f (-α) fun a _ => (hf a).1
      rw [nsmul_eq_mul] at this
      linarith
    have h2' : (2 : ℝ) ≤ r := by exact_mod_cast h2
    have e : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [e]
    nlinarith [(hf u).2, mul_nonneg (by linarith : (0 : ℝ) ≤ r - 2) hα,
      mul_nonneg (by linarith : (0 : ℝ) ≤ r - 2) hβ]
  · have : (((FreeVolume.hits G I u).card - 1 : ℕ) : ℝ) = 0 := by
      rw [show (FreeVolume.hits G I u).card - 1 = 0 by omega]; norm_num
    rw [this, mul_zero]

theorem excs_nonneg (k : ℕ) : 0 ≤ excs G k :=
  FreeVolume.excess_nonneg G _ (fun _ => zero_le_one) k

theorem signed_sum_lower {f : V → ℝ} {α β : ℝ} (hf : ∀ v, -α ≤ f v ∧ f v ≤ β) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (k : ℕ) :
    -(2 * (α + β)) * excs G k ≤
      S G (fun _ => 1) (fun I => I.card = k) (FreeVolume.signed G (fun _ => 1) f) := by
  rw [excs, FreeVolume.excess, ← S_const_mul]
  exact S_mono (fun _ => zero_le_one) fun I _ _ => signed_lower hf hα hβ I

section matched

variable {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
include h

/-- The defect of `v` at rank `k`. -/
def defect (_ : Matches G s) (k : ℕ) (v : V) : ℝ :=
  av G k v - indCount G k * (quot s (cd G v) k / bk s k)

theorem Matches.defect_sum {k : ℕ} (hk : 0 < bk s k) : ∑ v, defect h k v =
    (k + 1) * (indCount G (k + 1) - indCount G k * bk s (k + 1) / bk s k) := by
  unfold defect
  rw [sum_sub_distrib, av_sum, ← mul_sum, ← sum_div, h.quot_sum]
  field_simp

theorem Matches.defect_zero (v : V) : defect h 0 v = 0 := by
  have h1 : av G 0 v = 1 := by
    unfold av FreeVolume.avoiding
    rw [S_def, sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp [indep_empty, wt]
    · intro I _ hI; simp [hI]
  have h2 : (indCount G 0 : ℝ) = 1 := by rw [← coeff_ind, FreeVolume.coeff_zero]
  rw [defect, h1, h2]; simp [quot, bk]

/-- One step of the recurrence, tested against `f`. -/
theorem Matches.defect_step {k : ℕ} (hk : 0 < bk s k) (hk' : 0 < bk s (k + 1)) (f : V → ℝ) :
    ∑ v, f v * defect h (k + 1) v =
      ∑ v, ((∑ u, f u * (cd G u * quot s (cd G u) k)) / ((k + 1) * bk s (k + 1)) -
        cd G v * f v) * defect h k v +
      S G (fun _ => 1) (fun I => I.card = k + 1) (FreeVolume.signed G (fun _ => 1) f) := by
  rw [← FreeVolume.discrepancy]
  simp only [one_mul, sN_one, coeff_ind]
  set A := ∑ u, f u * (cd G u * quot s (cd G u) k) with hA
  have e1 : ∑ v, (A / ((k + 1) * bk s (k + 1)) - cd G v * f v) * defect h k v =
      A / ((k + 1) * bk s (k + 1)) * ∑ v, defect h k v - ∑ v, cd G v * f v * defect h k v := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have e2 : A / ((k + 1) * bk s (k + 1)) * ∑ v, defect h k v =
      ∑ u, f u * (cd G u * quot s (cd G u) k) *
        (indCount G (k + 1) / bk s (k + 1) - indCount G k / bk s k) := by
    rw [h.defect_sum hk, ← sum_mul, ← hA]
    field_simp
  rw [e1, e2, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have q : quot s (cd G v) (k + 1) = bk s (k + 1) - cd G v * quot s (cd G v) k := rfl
  unfold defect av
  rw [q]
  field_simp
  ring

/-- The accumulated error. -/
def err (G : SimpleGraph V) (D : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => D * err G D k + excs G (k + 1)

omit h in
theorem err_nonneg (D k : ℕ) : 0 ≤ err G D k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) ih) (excs_nonneg _)

/-- The averages appearing in the recurrence. -/
theorem Matches.average {D k : ℕ} (hD : ∀ v, cd G v ≤ D) (hk' : 0 < bk s (k + 1)) {f : V → ℝ}
    {α β : ℝ} (hf : ∀ v, -α ≤ f v ∧ f v ≤ β) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    -(D * α) ≤ (∑ u, f u * (cd G u * quot s (cd G u) k)) / ((k + 1) * bk s (k + 1)) ∧
    (∑ u, f u * (cd G u * quot s (cd G u) k)) / ((k + 1) * bk s (k + 1)) ≤ D * β := by
  have hpos : 0 < (k + 1 : ℝ) * bk s (k + 1) := by positivity
  have hd (u : V) : (cd G u : ℝ) ≤ D := by exact_mod_cast hD u
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos, ← h.quot_sum, mul_sum, mul_sum]
  constructor <;> refine sum_le_sum fun u _ => ?_
  · have q := h.quot_nonneg u k
    have h1 : -(D * α) ≤ f u * cd G u := by
      nlinarith [(hf u).1, hd u, (Nat.cast_nonneg (cd G u) : (0 : ℝ) ≤ cd G u)]
    nlinarith [mul_le_mul_of_nonneg_right h1 q]
  · have q := h.quot_nonneg u k
    have h1 : f u * cd G u ≤ D * β := by
      nlinarith [(hf u).2, hd u, (Nat.cast_nonneg (cd G u) : (0 : ℝ) ≤ cd G u)]
    nlinarith [mul_le_mul_of_nonneg_right h1 q]

theorem Matches.defect_lower {D : ℕ} (hD : ∀ v, cd G v ≤ D) (k : ℕ)
    (hk : k ≤ Fintype.card ι) (f : V → ℝ) (α β : ℝ) (hf : ∀ v, -α ≤ f v ∧ f v ≤ β)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    -(2 * (α + β)) * err G D k ≤ ∑ v, f v * defect h k v := by
  induction k generalizing f α β with
  | zero => simp [h.defect_zero, err]
  | succ k ih =>
    have p1 := h.bk_pos (k := k) (by omega)
    have p2 := h.bk_pos hk
    rw [h.defect_step p1 p2, err]
    obtain ⟨a1, a2⟩ := h.average hD p2 hf hα hβ
    set g := (∑ u, f u * (cd G u * quot s (cd G u) k)) / ((k + 1) * bk s (k + 1)) with hg
    have hd (u : V) : (cd G u : ℝ) ≤ D := by exact_mod_cast hD u
    have b := ih (by omega) (fun v => g - cd G v * f v) (D * β - g) (g + D * α)
      (fun v => by
        have c0 := (Nat.cast_nonneg (cd G v) : (0 : ℝ) ≤ cd G v)
        constructor
        · nlinarith [(hf v).2, hd v]
        · nlinarith [(hf v).1, hd v]) (by linarith) (by linarith)
    have c := signed_sum_lower (G := G) hf hα hβ (k + 1)
    have e : -(2 * (D * β - g + (g + D * α))) * err G D k =
      -(2 * (α + β)) * (D * err G D k) := by ring
    rw [e] at b
    linarith

omit h in
theorem excs_growth {D : ℕ} (hD : ∀ v, cd G v ≤ D) (k : ℕ) :
    ((Fintype.card V : ℝ) - k * D) * excs G k ≤ k * excs G (k + 1) := by
  have := FreeVolume.growth G (fun _ => 1) (fun _ => zero_le_one) D
    (fun v => by rw [sN_one]; exact_mod_cast hD v) k
  have m : 0 ≤ S G (fun _ => 1) (fun I => I.card = k + 1) (FreeVolume.multi G (fun _ => 1)) :=
    S_nonneg (fun _ => zero_le_one) fun I _ _ => sum_nonneg fun u _ => by split_ifs <;> norm_num
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  unfold excs
  linarith

omit h in
theorem err_le {D K : ℕ} (hD : ∀ v, cd G v ≤ D) (hK : 4 * K * D ≤ Fintype.card V) (k : ℕ)
    (hk : k ≤ K) : 2 * D * err G D k ≤ excs G (k + 1) := by
  induction k with
  | zero => simpa [err] using excs_nonneg 1
  | succ k ih =>
    have i := ih (by omega)
    have g := excs_growth hD (k + 1)
    have hK' : (4 * K * D : ℝ) ≤ Fintype.card V := by exact_mod_cast hK
    have hk' : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hk
    have p0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have e0 := excs_nonneg (G := G) (k + 1)
    have l : ((k + 1 : ℕ) : ℝ) * (3 * D * excs G (k + 1)) ≤
        ((k + 1 : ℕ) : ℝ) * excs G (k + 1 + 1) := by
      refine le_trans ?_ g
      have : ((k + 1 : ℕ) : ℝ) * (3 * D) ≤ (Fintype.card V : ℝ) - ((k + 1 : ℕ) : ℝ) * D := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this e0]
    have l' := le_of_mul_le_mul_left l p0
    rw [err]
    nlinarith [mul_le_mul_of_nonneg_left i d0]

/-- The comparison holds at rank `k` if the accumulated error is at most the excess. -/
theorem Matches.rank_of_err {D k : ℕ} (hD : ∀ v, cd G v ≤ D)
    (he : 2 * D * err G D (k - 1) ≤ excs G k) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  by_cases hm : k ≤ Fintype.card ι
  swap
  · have z : bk s (k + 1) = 0 := esym_eq_zero (by rw [card_univ]; omega)
    rw [z, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (h.bk_nonneg k)
  have pk := h.bk_pos hm
  have key : 0 ≤ ∑ v, defect h k v := by
    rcases k with _ | k
    · simp [h.defect_zero]
    · have p1 := h.bk_pos (k := k) (by omega)
      have st := h.defect_step p1 pk (fun _ => 1)
      simp only [one_mul] at st
      rw [st]
      have hf : ∀ v : V, -(0 : ℝ) ≤ (fun _ => (1 : ℝ)) v ∧ (fun _ : V => (1 : ℝ)) v ≤ 1 :=
        fun v => by norm_num
      obtain ⟨a1, a2⟩ := h.average hD pk hf le_rfl zero_le_one
      simp only [one_mul, mul_zero, neg_zero, mul_one] at a1 a2
      set g := (∑ u, (cd G u : ℝ) * quot s (cd G u) k) / ((k + 1) * bk s (k + 1)) with hg
      have hd (u : V) : (cd G u : ℝ) ≤ D := by exact_mod_cast hD u
      have b := h.defect_lower hD k (by omega) (fun v => g - cd G v * 1) (D - g) g
        (fun v => by
          have c0 := (Nat.cast_nonneg (cd G v) : (0 : ℝ) ≤ cd G v)
          constructor
          · linarith [hd v]
          · linarith) (by linarith) a1
      have c : S G (fun _ => 1) (fun I => I.card = k + 1)
          (FreeVolume.signed G (fun _ => 1) (fun _ => 1)) = excs G (k + 1) := by
        refine S_congr (fun _ _ => Iff.rfl) fun I _ _ => ?_
        rw [FreeVolume.signed, FreeVolume.overlap]
        refine sum_congr rfl fun u _ => ?_
        split_ifs with h2
        · rw [Nat.cast_sub (by omega)]; simp
        · rw [show (FreeVolume.hits G I u).card - 1 = 0 by omega]; simp
      have e : 2 * D * err G D k ≤ excs G (k + 1) := he
      rw [c]
      have e' : -(2 * (D - g + g)) * err G D k = -(2 * D * err G D k) := by ring
      rw [e'] at b
      linarith
  rw [h.defect_sum pk] at key
  have k1 : (0 : ℝ) < k + 1 := by positivity
  have := nonneg_of_mul_nonneg_right key k1
  rw [sub_nonneg, div_le_iff₀ pk] at this
  exact this

/-- **Small ranks.** The comparison holds for `4 (k - 1) D ≤ n`. -/
theorem Matches.low_rank {D k : ℕ} (hD : ∀ v, cd G v ≤ D) (hk : 4 * (k - 1) * D ≤ Fintype.card V) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  refine h.rank_of_err hD ?_
  rcases k with _ | k
  · simpa [err] using excs_nonneg 0
  · exact err_le hD (K := k) (by simpa using hk) k le_rfl

/-- The comparison holds for `k ≤ 2` without any condition on the order. -/
theorem Matches.rank_two {k : ℕ} (hk : k ≤ 2) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  refine h.rank_of_err (D := Fintype.card V) (fun v => card_le_univ _) ?_
  have e1 : excs G 1 = 0 := by
    unfold excs FreeVolume.excess
    rw [S_ind]
    refine sum_eq_zero fun I hI => ?_
    have hc := (mem_ind.1 hI).2
    rw [FreeVolume.overlap]
    refine sum_eq_zero fun u _ => ?_
    have : (FreeVolume.hits G I u).card ≤ 1 := hc ▸ card_le_card (by
      unfold FreeVolume.hits; exact inter_subset_left)
    rw [show (FreeVolume.hits G I u).card - 1 = 0 by omega]; simp
  have e0 : err G (Fintype.card V) (k - 1) = 0 := by
    interval_cases k <;> simp [err, e1]
  rw [e0, mul_zero]; exact excs_nonneg k

end matched

end FixedSize
