import Scores.Star

/-!
# The corrected variance bound on every graph

`core` proves the bound with an explicit nonnegative remainder, from which equality is read off.
-/

open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]

/-- stars used in the bound: single vertices, edges and stars with at least two leaves. -/
def stars (G : SimpleGraph V) (lt : V → V → Prop) : Finset (V × Finset V) :=
  univ.filter fun q => q.2 ∈ fam G (nO G q.1) ∧ (q.2.card = 1 → ∀ j ∈ q.2, lt q.1 j)

theorem stars_inj {G : SimpleGraph V} {lt : V → V → Prop} (has : ∀ a b, lt a b → ¬ lt b a) :
    ∀ q ∈ stars G lt, ∀ r ∈ stars G lt, body q = body r → q = r := by
  rintro ⟨i, T⟩ hq ⟨j, U⟩ hr h
  simp only [stars, mem_filter, mem_univ, true_and] at hq hr
  have sq := star_of_fam G hq.1
  have sr := star_of_fam G hr.1
  have hi : i ∉ T := sq.center_notMem
  have hj : j ∉ U := sr.center_notMem
  have hcard : T.card = U.card := by
    have := congrArg card h
    simp only [body, card_insert_of_notMem hi, card_insert_of_notMem hj] at this
    omega
  by_cases hij : i = j
  · subst hij
    have : T = U := by
      rw [← erase_insert hi, ← erase_insert hj]
      exact congrArg (fun A => A.erase i) h
    rw [this]
  exfalso
  have hiU : i ∈ U := by
    have : i ∈ body (j, U) := h ▸ mem_insert_self _ _
    exact (mem_insert.1 this).resolve_left hij
  have hjT : j ∈ T := by
    have : j ∈ body (i, T) := h ▸ mem_insert_self _ _
    exact (mem_insert.1 this).resolve_left (Ne.symm hij)
  by_cases h1 : T.card = 1
  · exact has _ _ (hq.2 h1 j hjT) (hr.2 (hcard ▸ h1) i hiU)
  · have h2 : 1 < T.card := by
      have := card_pos.2 ⟨j, hjT⟩
      omega
    obtain ⟨t, ht, htj⟩ := exists_mem_ne h2 j
    have htU : t ∈ U := by
      have : t ∈ body (j, U) := h ▸ mem_insert_of_mem ht
      exact (mem_insert.1 this).resolve_left htj
    exact sr.2 i hiU t htU (sq.1 t ht)

/-- symmetric sums over edges. -/
theorem sum_edges {G : SimpleGraph V} {lt : V → V → Prop} (has : ∀ a b, lt a b → ¬ lt b a)
    (htot : ∀ a b, a ≠ b → lt a b ∨ lt b a) {g : V → V → ℝ} (hg : ∀ a b, g a b = g b a) :
    ∑ i, ∑ j ∈ nO G i, g i j = 2 * ∑ i, ∑ j ∈ nO G i, if lt i j then g i j else 0 := by
  have conv : ∀ φ : V → V → ℝ, ∑ i, ∑ j ∈ nO G i, φ i j = ∑ i, ∑ j, if G.Adj i j then φ i j else 0 := by
    intro φ
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter]
    exact sum_congr (by ext j; simp [mem_nO]) fun _ _ => rfl
  have h1 : ∑ i, ∑ j ∈ nO G i, g i j = (∑ i, ∑ j ∈ nO G i, if lt i j then g i j else 0) +
      ∑ i, ∑ j ∈ nO G i, if lt j i then g i j else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := G.ne_of_adj (mem_nO.1 hj)
    rcases htot i j hne with h | h
    · simp [h, has _ _ h]
    · simp [h, has _ _ h]
  have h2 : (∑ i, ∑ j ∈ nO G i, if lt j i then g i j else 0) =
      ∑ i, ∑ j ∈ nO G i, if lt i j then g i j else 0 := by
    rw [conv, conv, sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [G.adj_comm j i, hg j i]
  rw [h1, h2]
  ring

/-- swapping the two ends of an edge. -/
theorem sum_swap (G : SimpleGraph V) (g : V → V → ℝ) :
    ∑ i, ∑ j ∈ nO G i, g i j = ∑ i, ∑ j ∈ nO G i, g j i :=
  sum_comm' fun i j => by simp [mem_nO, G.adj_comm]

/-- the stars with at least two leaves at a center. -/
def big (G : SimpleGraph V) (i : V) : Finset (Finset V) :=
  (fam G (nO G i)).filter (fun T => 2 ≤ T.card)

/-- **Vertices, edges and stars in the variance.** -/
theorem variance_stars (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) :
    ∑ i, x i * Zv G x i ^ 2 * c i ^ 2 +
      1 / 2 * ∑ i, ∑ j ∈ nO G i, x i * x j * be G x i j ^ 2 * (c i - c j) ^ 2 +
      ∑ i, ∑ T ∈ big G i, x i * wt x T * av G x (nbs G (body (i, T))) ^ 2 *
        (c i - ∑ j ∈ T, c j) ^ 2 ≤
      Z G x * S G x (fun _ => True) (fun I => (∑ v ∈ I, c v) ^ 2) -
        S G x (fun _ => True) (fun I => ∑ v ∈ I, c v) ^ 2 := by
  let e := Fintype.equivFin V
  let lt : V → V → Prop := fun a b => e a < e b
  have has : ∀ a b, lt a b → ¬ lt b a := fun a b h h' => lt_asymm h h'
  have htot : ∀ a b, a ≠ b → lt a b ∨ lt b a := fun a b h => lt_or_gt_of_ne (e.injective.ne h)
  have h := switching G hx c (stars G lt)
    (fun q hq => star_of_fam G (by simp only [stars, mem_filter] at hq; exact hq.2.1))
    (stars_inj has)
  refine le_trans (le_of_eq ?_) h
  symm
  rw [sum_edges has htot (fun a b => by rw [be_comm]; ring)]
  rw [stars, sum_filter, Fintype.sum_prod_type, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    one_mul, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hrw : ∀ T : Finset V, (if T ∈ fam G (nO G i) ∧ (T.card = 1 → ∀ j ∈ T, lt i j) then
      mass G x (i, T) * (c i - ∑ j ∈ T, c j) ^ 2 else 0) =
      if T ∈ fam G (nO G i) then (if (T.card = 1 → ∀ j ∈ T, lt i j) then
        mass G x (i, T) * (c i - ∑ j ∈ T, c j) ^ 2 else 0) else 0 := fun T => ite_and ..
  simp only [hrw]
  rw [← sum_filter, filter_univ_mem, fam_split G i]
  congr 1
  · congr 1
    · simp [mass, wt, nbs_body, nbs_empty, av_nb]
    · refine sum_congr rfl fun j _ => ?_
      simp [mass, wt, nbs_body, nbs_single, be]
  · refine sum_congr rfl fun T hT => ?_
    have h2 : 2 ≤ T.card := (mem_filter.1 hT).2
    rw [ite_eq_left (fun h => by omega)]
    rfl

/-! ### the dual vector -/

/-- diagonal entry of the transport matrix. -/
def Md (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  1 + x i + ∑ j ∈ nO G i, x j * (be G x i j / Zv G x i)

/-- off-diagonal entry on an edge. -/
def Mo (G : SimpleGraph V) (x : V → ℝ) (i j : V) : ℝ := x j * (1 - be G x i j / Zv G x i)

/-- transported vector. -/
def Mv (G : SimpleGraph V) (x z : V → ℝ) (i : V) : ℝ :=
  Md G x i * z i + ∑ j ∈ nO G i, Mo G x i j * z j

/-- the denominator with probabilities. -/
def Ls (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  Rw G x i + (1 + sN G x i) * Md G x i +
    ∑ j ∈ nO G i, x j * (1 + sN G x j) * (1 - be G x i j / Zv G x j)

/-- the denominator which uses activities only. -/
def Ld (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  (1 + sN G x i) ^ 2 + Rw G x i + ∑ j ∈ nO G i, x j * (1 + sN G x j) * (1 - 1 / Ww G x i j)

/-- loss in the Cauchy–Schwarz step of row `i`. -/
def Df (G : SimpleGraph V) (x z : V → ℝ) (i : V) : ℝ :=
  (1 + sN G x i) * (Md G x i * z i ^ 2 + ∑ j ∈ nO G i, Mo G x i j * z j ^ 2) - Mv G x z i ^ 2

section
variable (G : SimpleGraph V) {x : V → ℝ}

theorem sN_split (x : V → ℝ) (i : V) : sN G x i = x i + ∑ j ∈ nO G i, x j := by
  rw [sN, nO, add_sum_erase _ _ (self_mem_nb G i)]

theorem Zv_pos' (hx : ∀ v, 0 ≤ x v) (i : V) : 0 < Zv G x i := lt_of_lt_of_le one_pos (one_le_Zv hx i)

theorem ratio_le_one (hx : ∀ v, 0 ≤ x v) (i j : V) : be G x i j / Zv G x i ≤ 1 :=
  (div_le_one (Zv_pos' G hx i)).2 (be_le_left G hx i j)

theorem be_nonneg (hx : ∀ v, 0 ≤ x v) (i j : V) : 0 ≤ be G x i j :=
  zero_le_one.trans (one_le_av G hx _)

theorem Mo_nonneg (hx : ∀ v, 0 ≤ x v) (i j : V) : 0 ≤ Mo G x i j :=
  mul_nonneg (hx j) (sub_nonneg.2 (ratio_le_one G hx i j))

theorem Md_ge_one (hx : ∀ v, 0 ≤ x v) (i : V) : 1 ≤ Md G x i := by
  have : 0 ≤ ∑ j ∈ nO G i, x j * (be G x i j / Zv G x i) := sum_nonneg fun j _ =>
    mul_nonneg (hx j) (div_nonneg (be_nonneg G hx i j) (Zv_pos' G hx i).le)
  rw [Md]
  linarith [hx i]

theorem row_sum (x : V → ℝ) (i : V) : Md G x i + ∑ j ∈ nO G i, Mo G x i j = 1 + sN G x i := by
  rw [sN_split, Md]
  simp only [Mo, mul_sub, mul_one, sum_sub_distrib]
  ring

theorem Df_nonneg (hx : ∀ v, 0 ≤ x v) (z : V → ℝ) (i : V) : 0 ≤ Df G x z i := by
  have hs := row_sum G x i
  have hm := Md_ge_one G hx i
  have hP : 0 ≤ ∑ j ∈ nO G i, Mo G x i j := sum_nonneg fun j _ => Mo_nonneg G hx i j
  have hcs : (∑ j ∈ nO G i, Mo G x i j * z j) ^ 2 ≤
      (∑ j ∈ nO G i, Mo G x i j) * ∑ j ∈ nO G i, Mo G x i j * z j ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => Mo_nonneg G hx i j)
      (fun j _ => mul_nonneg (Mo_nonneg G hx i j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
  -- the mixed term
  have hmix : 0 ≤ ∑ j ∈ nO G i, Mo G x i j * (z i - z j) ^ 2 := sum_nonneg fun j _ =>
    mul_nonneg (Mo_nonneg G hx i j) (sq_nonneg _)
  have hex : ∑ j ∈ nO G i, Mo G x i j * (z i - z j) ^ 2 = z i ^ 2 * ∑ j ∈ nO G i, Mo G x i j -
      2 * z i * ∑ j ∈ nO G i, Mo G x i j * z j + ∑ j ∈ nO G i, Mo G x i j * z j ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hex] at hmix
  rw [Df, Mv, ← hs]
  nlinarith [mul_nonneg (zero_le_one.trans hm) hmix]

/-- at a vanishing coordinate the loss controls the neighbors. -/
theorem Df_lower (hx : ∀ v, 0 ≤ x v) {z : V → ℝ} {i j : V} (hz : z i = 0) (hij : G.Adj i j) :
    Mo G x i j * z j ^ 2 ≤ Df G x z i := by
  have hs := row_sum G x i
  have hm := Md_ge_one G hx i
  have hcs : (∑ j ∈ nO G i, Mo G x i j * z j) ^ 2 ≤
      (∑ j ∈ nO G i, Mo G x i j) * ∑ j ∈ nO G i, Mo G x i j * z j ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => Mo_nonneg G hx i j)
      (fun j _ => mul_nonneg (Mo_nonneg G hx i j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
  have h1 : Mo G x i j * z j ^ 2 ≤ ∑ j ∈ nO G i, Mo G x i j * z j ^ 2 :=
    single_le_sum (f := fun j => Mo G x i j * z j ^ 2)
      (fun j _ => mul_nonneg (Mo_nonneg G hx i j) (sq_nonneg _)) (mem_nO.2 hij)
  have h0 : 0 ≤ Mo G x i j * z j ^ 2 := mul_nonneg (Mo_nonneg G hx i j) (sq_nonneg _)
  rw [Df, Mv, hz, ← hs]
  nlinarith [mul_nonneg (sub_nonneg.2 hm) (h0.trans h1)]

theorem Md_le (hx : ∀ v, 0 ≤ x v) (i : V) : Md G x i ≤ 1 + sN G x i := by
  rw [← row_sum G x i]
  linarith [sum_nonneg (s := nO G i) fun j _ => Mo_nonneg G hx i j]

theorem Md_lt (hx : ∀ v, 0 ≤ x v) {i j t : V} (hij : G.Adj i j) (hjt : G.Adj j t)
    (hit : i ≠ t) (hn : ¬ G.Adj i t) (hj : 0 < x j) (ht : 0 < x t) :
    0 < Mo G x i j ∧ Md G x i < 1 + sN G x i := by
  have h1 : 0 < Mo G x i j := by
    have := be_lt G hx ht (mem_nb.2 (Or.inr hjt)) (i := i)
      (fun h => (mem_nb.1 h).elim (fun h => hit h.symm) hn)
    exact mul_pos hj (sub_pos.2 ((div_lt_one (Zv_pos' G hx i)).2 this))
  refine ⟨h1, ?_⟩
  have h2 : Mo G x i j ≤ ∑ j ∈ nO G i, Mo G x i j :=
    single_le_sum (f := fun j => Mo G x i j) (fun j _ => Mo_nonneg G hx i j) (mem_nO.2 hij)
  rw [← row_sum G x i]
  linarith

theorem H_pos (hx : ∀ v, 0 ≤ x v) (i : V) : 0 < 1 + sN G x i :=
  add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx i)

theorem Ls_gap (hx : ∀ v, 0 ≤ x v) (i : V) :
    Ls G x i + (1 + sN G x i) * (1 + sN G x i - Md G x i) ≤ Ld G x i := by
  have : ∑ j ∈ nO G i, x j * (1 + sN G x j) * (1 - be G x i j / Zv G x j) ≤
      ∑ j ∈ nO G i, x j * (1 + sN G x j) * (1 - 1 / Ww G x i j) := by
    refine sum_le_sum fun j hj => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx j) (H_pos G hx j).le)
    have hW : 0 < Ww G x i j := lt_of_lt_of_le one_pos (Ww_ge_one G hx i j)
    have := Zv_le_Ww G hx (mem_nO.1 hj)
    have : 1 / Ww G x i j ≤ be G x i j / Zv G x j := by
      rw [div_le_div_iff₀ hW (Zv_pos' G hx j)]
      linarith
    linarith
  rw [Ls, Ld]
  nlinarith

theorem Ls_pos (hx : ∀ v, 0 ≤ x v) (i : V) : 0 < Ls G x i := by
  have h1 := Rw_nonneg G hx i
  have h2 := mul_pos (H_pos G hx i) (lt_of_lt_of_le one_pos (Md_ge_one G hx i))
  have h3 : 0 ≤ ∑ j ∈ nO G i, x j * (1 + sN G x j) * (1 - be G x i j / Zv G x j) :=
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hx j) (H_pos G hx j).le)
      (sub_nonneg.2 ((div_le_one (Zv_pos' G hx j)).2 (be_le_right G hx i j)))
  rw [Ls]; linarith

/-- the vector identity: a linear functional through vertices and stars. -/
theorem transport_identity (hx : ∀ v, 0 ≤ x v) (z c : V → ℝ) :
    Z G x * ∑ i, x i * z i * c i = ∑ i, x i * Zv G x i * Mv G x z i * c i +
      ∑ i, ∑ T ∈ big G i, x i * wt x T * av G x (nbs G (body (i, T))) * z i *
        (c i - ∑ j ∈ T, c j) := by
  -- negative leaf terms
  have leaf : ∀ i, ∑ T ∈ big G i, wt x T * av G x (nbs G (body (i, T))) * ∑ j ∈ T, c j =
      ∑ j ∈ nO G i, c j * (x j * (Zv G x j - be G x i j)) := by
    intro i
    have : ∀ T ∈ big G i, wt x T * av G x (nbs G (body (i, T))) * ∑ j ∈ T, c j =
        ∑ j ∈ nO G i, c j * (if j ∈ T then wt x T * av G x (nbs G (body (i, T))) else 0) := by
      intro T hT
      have hs : T ⊆ nO G i := (mem_fam.1 (mem_filter.1 hT).1).1
      rw [mul_sum, ← sum_subset hs (fun j _ hj => by simp [hj])]
      exact sum_congr rfl fun j hj => by simp only [hj, ite_true]; ring
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum, big, star_leaf G x (mem_nO.1 hj)]
  have swap : ∑ i, x i * z i * ∑ j ∈ nO G i, c j * (x j * (Zv G x j - be G x i j)) =
      ∑ i, x i * Zv G x i * c i * ∑ j ∈ nO G i, Mo G x i j * z j := by
    simp only [mul_sum]
    rw [sum_swap G]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have := (Zv_pos' G hx i).ne'
    rw [Mo, be_comm G x j i]
    field_simp
  have per : ∀ i, Z G x * (x i * z i * c i) = x i * Zv G x i * c i * (Md G x i * z i) +
      (∑ T ∈ big G i, x i * wt x T * av G x (nbs G (body (i, T))) * z i *
        (c i - ∑ j ∈ T, c j)) +
      x i * z i * ∑ j ∈ nO G i, c j * (x j * (Zv G x j - be G x i j)) := by
    intro i
    have h1 : ∑ T ∈ big G i, x i * wt x T * av G x (nbs G (body (i, T))) * z i *
        (c i - ∑ j ∈ T, c j) = x i * z i * c i * (∑ T ∈ big G i, wt x T *
          av G x (nbs G (body (i, T)))) - x i * z i * ∑ T ∈ big G i, wt x T *
            av G x (nbs G (body (i, T))) * ∑ j ∈ T, c j := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by ring
    have h2 : Zv G x i * Md G x i = (1 + x i) * Zv G x i + ∑ j ∈ nO G i, x j * be G x i j := by
      have := (Zv_pos' G hx i).ne'
      rw [Md, mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ => by field_simp
    have h3 := star_mass G x i
    change Z G x = _ + ∑ T ∈ big G i, _ at h3
    rw [h1, leaf i, h3, ← h2]
    ring
  rw [mul_sum, sum_congr rfl (fun i _ => per i), sum_add_distrib, sum_add_distrib, swap]
  have : ∑ i, x i * Zv G x i * Mv G x z i * c i =
      ∑ i, x i * Zv G x i * c i * (Md G x i * z i) +
        ∑ i, x i * Zv G x i * c i * ∑ j ∈ nO G i, Mo G x i j * z j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Mv]; ring
  rw [this]
  ring

/-- the quadratic cost of the dual vector. -/
theorem cost_identity (z : V → ℝ) :
    ∑ i, x i * Mv G x z i ^ 2 + ∑ i, ∑ T ∈ big G i, x i * wt x T * z i ^ 2 +
      ∑ i, x i * Df G x z i = ∑ i, x i * Ls G x i * z i ^ 2 := by
  have h1 : ∑ i, x i * ((1 + sN G x i) * ∑ j ∈ nO G i, Mo G x i j * z j ^ 2) =
      ∑ i, x i * z i ^ 2 * ∑ j ∈ nO G i, x j * (1 + sN G x j) * (1 - be G x i j / Zv G x j) := by
    simp only [mul_sum]
    rw [sum_swap G]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Mo, be_comm G x j i]
    ring
  have h2 : ∀ i, ∑ T ∈ big G i, x i * wt x T * z i ^ 2 = x i * z i ^ 2 * Rw G x i := by
    intro i
    rw [Rw, mul_sum]
    exact sum_congr rfl fun T _ => by ring
  have h3 : ∑ i, x i * Df G x z i = ∑ i, x i * ((1 + sN G x i) * (Md G x i * z i ^ 2)) +
      ∑ i, x i * ((1 + sN G x i) * ∑ j ∈ nO G i, Mo G x i j * z j ^ 2) -
        ∑ i, x i * Mv G x z i ^ 2 := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Df]; ring
  rw [h3, h1, sum_congr rfl (fun i _ => h2 i)]
  have h4 : ∑ i, x i * Ls G x i * z i ^ 2 = ∑ i, x i * z i ^ 2 * Rw G x i +
      ∑ i, x i * ((1 + sN G x i) * (Md G x i * z i ^ 2)) +
      ∑ i, x i * z i ^ 2 * ∑ j ∈ nO G i, x j * (1 + sN G x j) * (1 - be G x i j / Zv G x j) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Ls]; ring
  rw [h4]
  ring

/-- unnormalized variance of a score. -/
def uvar (G : SimpleGraph V) (x c : V → ℝ) : ℝ :=
  Z G x * S G x (fun _ => True) (fun I => (∑ v ∈ I, c v) ^ 2) -
    S G x (fun _ => True) (fun I => ∑ v ∈ I, c v) ^ 2

/-- **Core bound with remainder.** -/
theorem core (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) :
    Z G x ^ 2 * ∑ i, x i * c i ^ 2 / Ls G x i +
      1 / 2 * ∑ i, ∑ j ∈ nO G i, x i * x j * be G x i j ^ 2 * (c i - c j) ^ 2 +
      ∑ i, x i * Df G x (fun v => Z G x * c v / Ls G x v) i ≤ uvar G x c := by
  set z : V → ℝ := fun v => Z G x * c v / Ls G x v with hz
  have hV := variance_stars G hx c
  have hT := transport_identity G hx z c
  have hC := cost_identity G (x := x) z
  have h1 : 2 * ∑ i, x i * Zv G x i * Mv G x z i * c i ≤
      ∑ i, x i * Zv G x i ^ 2 * c i ^ 2 + ∑ i, x i * Mv G x z i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    nlinarith [mul_nonneg (hx i) (sq_nonneg (Zv G x i * c i - Mv G x z i))]
  have h2 : 2 * ∑ i, ∑ T ∈ big G i, x i * wt x T * av G x (nbs G (body (i, T))) * z i *
        (c i - ∑ j ∈ T, c j) ≤
      ∑ i, ∑ T ∈ big G i, x i * wt x T * av G x (nbs G (body (i, T))) ^ 2 *
        (c i - ∑ j ∈ T, c j) ^ 2 + ∑ i, ∑ T ∈ big G i, x i * wt x T * z i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    nlinarith [mul_nonneg (mul_nonneg (hx i) (wt_nonneg hx T))
      (sq_nonneg (av G x (nbs G (body (i, T))) * (c i - ∑ j ∈ T, c j) - z i))]
  have h3 : Z G x * ∑ i, x i * z i * c i = Z G x ^ 2 * ∑ i, x i * c i ^ 2 / Ls G x i := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hz]; ring
  have h4 : ∑ i, x i * Ls G x i * z i ^ 2 = Z G x ^ 2 * ∑ i, x i * c i ^ 2 / Ls G x i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := (Ls_pos G hx i).ne'
    simp only [hz]
    field_simp
  rw [uvar]
  linarith
end

end DaviesKangOccupancy
