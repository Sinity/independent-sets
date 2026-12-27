import Statistics.Test

/-!
# When the bound is attained

On a union of cliques every loss in the test-function argument can be computed. Equality makes the
residual vanish at every independent set. This forces the directions `e` to be unit vectors,
constant on each clique, and every legal insertion of `v` to change `f` by exactly `e v`.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V] {ι : Type} [Fintype ι]
namespace Stat

/-- `f` is exactly additive with unit directions that agree along edges. -/
structure Rigid (f : Finset V → ι → ℝ) (e : V → ι → ℝ) (G : SimpleGraph V) : Prop where
  unit : ∀ v, ∑ c, (e v c) ^ 2 = 1
  edge : ∀ u v, G.Adj u v → e u = e v
  step : ∀ v J, v ∉ J → Indep G (insert v J) → ∀ c, f (insert v J) c - f J c = e v c

section cluster
variable {G : SimpleGraph V} {x : V → ℝ}

theorem cluster_vac (hG : Cluster G) (hx : ∀ v, 0 ≤ x v) (v : V) :
    vac G x v = 1 / (1 + sN G x v) := by
  have h1 : 0 < Zv G x v := one_pos.trans_le (one_le_Zv hx v)
  have h2 : 0 < 1 + sN G x v := add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx v)
  rw [vac, cluster_Z hG x v]
  field_simp

theorem cluster_vb (hG : Cluster G) (hx : ∀ v, 0 ≤ x v) :
    vb G x = ∑ v, x v * vac G x v ^ 2 := by
  unfold vb
  apply sum_congr rfl
  intro v _
  rw [cluster_vac hG hx v, one_div_pow, mul_one_div]

theorem cluster_vac_nb (hG : Cluster G) {v i : V} (hi : i ∈ nb G v) :
    vac G x i = vac G x v := by
  rw [vac, vac, Zv, Zv, cluster_nb_eq hG hi]

theorem cluster_row (hG : Cluster G) (x : V → ℝ) (i : V) : row G x i = Z G x := by
  have h : ∀ j, (if G.Adj i j then x j * Zij G x i j else 0) =
      Zv G x i * (if G.Adj i j then x j else 0) := by
    intro j
    by_cases h : G.Adj i j
    · have : Zij G x i j = Zv G x i := by
        rw [← Zij_self, Zij, Zij, cluster_nb_eq hG (mem_nb.2 (Or.inr h))]
      simp [h, this]; ring
    · simp [h]
  have hs : sN G x i = x i + ∑ j, (if G.Adj i j then x j else 0) := by
    have : nb G i = insert i (univ.filter fun j => G.Adj i j) := by ext u; simp [mem_nb]
    rw [sN, this, sum_insert (by simp), sum_filter]
  rw [row, sum_congr rfl (fun j _ => h j), ← mul_sum, cluster_Z hG x i, hs]
  ring

omit [Fintype ι] in
/-- The change of the test function under a legal insertion. -/
theorem cluster_diff (hG : Cluster G) (e : V → ι → ℝ) {v : V} {J : Finset V}
    (hv : v ∉ J) (hJ : Indep G (insert v J)) (c : ι) :
    ∑ i, (vac G x i * e i c) * Yi G x i (insert v J) - ∑ i, (vac G x i * e i c) * Yi G x i J =
      vac G x v * (e v c + ∑ i ∈ nb G v, x i * e i c) := by
  have hd : Disjoint J (nb G v) := by
    rw [disjoint_left]
    intro u hu hn
    rcases mem_nb.1 hn with rfl | h
    · exact hv hu
    · exact hJ v (mem_insert_self _ _) u (mem_insert_of_mem hu) h
  have pt : ∀ i, (vac G x i * e i c) * Yi G x i (insert v J) - (vac G x i * e i c) * Yi G x i J =
      (if i = v then vac G x v * e v c else 0) +
        (if i ∈ nb G v then vac G x v * (x i * e i c) else 0) := by
    intro i
    have hins : Disjoint (insert v J) (nb G i) ↔ (v ∉ nb G i ∧ Disjoint J (nb G i)) :=
      disjoint_insert_left
    by_cases hi : i ∈ nb G v
    · have e1 : nb G i = nb G v := cluster_nb_eq hG hi
      have h1 : ¬ Disjoint (insert v J) (nb G i) := fun h =>
        (hins.1 h).1 (e1 ▸ self_mem_nb G v)
      have h2 : Disjoint J (nb G i) := e1 ▸ hd
      have h3 : i ∉ J := fun h => disjoint_left.1 hd h hi
      rw [cluster_vac_nb hG hi]
      by_cases h : i = v
      · subst h; simp [Yi, h1, h2, h3, hi]; ring
      · simp [Yi, h1, h2, h3, hi, h]; ring
    · have h0 : i ≠ v := fun h => hi (h ▸ self_mem_nb G v)
      have h1 : v ∉ nb G i := fun h => hi (mem_nb_comm.1 h)
      have h2 : Disjoint (insert v J) (nb G i) ↔ Disjoint J (nb G i) := by
        rw [hins]; simp [h1]
      simp [Yi, h0, hi, h2]
  rw [← sum_sub_distrib, sum_congr rfl (fun i _ => pt i), sum_add_distrib, sum_ite_eq',
    ite_eq_left (mem_univ v), ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
  ring

theorem rigid_of_eq {f : Finset V → ι → ℝ} {e : V → ι → ℝ} (hG : Cluster G) (hx : ∀ v, 0 < x v)
    (he : ∀ v, ∑ c, (e v c)^2 ≤ 1) (hf : Inc f e G) (h : vgf f G x = 0) : Rigid f e G := by
  have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
  have hZ := Z_pos (G := G) hx0
  have hlow := varf_lower G hx0 he hf
  have hE := energy_nonneg G hx0 (vac G x)
  have hvar : varf f G x = ∑ i, x i * vac G x i ^ 2 := by
    rw [← cluster_vb hG hx0]; exact sub_eq_zero.1 h
  rw [hvar] at hlow
  have hsum : ∑ c, S G x (fun _ => True) (fun I => (res f e G x (vac G x) c I) ^ 2) ≤ 0 := by
    linarith only [hlow, hE]
  have hzero : ∀ c, S G x (fun _ => True) (fun I => (res f e G x (vac G x) c I) ^ 2) = 0 := by
    have h0 := (sum_eq_zero_iff_of_nonneg (fun c (_ : c ∈ univ) =>
      res_nonneg f e G hx0 (vac G x) c)).1 (le_antisymm hsum (sum_nonneg fun c _ =>
        res_nonneg f e G hx0 (vac G x) c))
    exact fun c => h0 c (mem_univ c)
  have hres : ∀ I, Indep G I → ∀ c, res f e G x (vac G x) c I = 0 := by
    intro I hI c
    have h0 := hzero c
    rw [S, sum_eq_zero_iff_of_nonneg (fun I _ => mul_nonneg (wt_nonneg hx0 I) (sq_nonneg _))] at h0
    have h1 := h0 I (by simp [hI])
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_left (wt_pos hx I).ne')
  have hdiff : ∀ v J, v ∉ J → Indep G (insert v J) → ∀ c, f (insert v J) c - f J c =
      vac G x v * (e v c + ∑ i ∈ nb G v, x i * e i c) := by
    intro v J hv hJ c
    have hJ' : Indep G J := fun a ha b hb => hJ a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    have h1 := hres _ hJ c
    have h2 := hres _ hJ' c
    rw [← cluster_diff hG e hv hJ c]
    unfold res at h1 h2
    linarith only [h1, h2]
  have hdot : ∀ v i, ∑ c, e v c * e i c ≤ 1 := by
    intro v i
    have h : ∑ c, e v c * e i c ≤ ∑ c, ((e v c)^2 + (e i c)^2) / 2 := by
      apply sum_le_sum; intro c _; nlinarith only [sq_nonneg (e v c - e i c)]
    rw [← sum_div, sum_add_distrib] at h
    linarith only [h, he v, he i]
  have key : ∀ v, ∑ c, e v c * e v c = 1 ∧ ∀ i ∈ nb G v, ∑ c, e v c * e i c = 1 := by
    intro v
    have hs : 0 < 1 + sN G x v := add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx0 v)
    have hi1 : Indep G (insert v ∅) := by
      intro a ha b hb hab
      simp only [insert_empty_eq, mem_singleton] at ha hb
      subst ha; subst hb; exact G.irrefl hab
    have h1 := hf v ∅ (notMem_empty v) hi1
    have h2 : ∑ c, e v c * (f (insert v ∅) c - f ∅ c) =
        vac G x v * (∑ c, e v c * e v c + ∑ i ∈ nb G v, x i * ∑ c, e v c * e i c) := by
      rw [sum_congr rfl (fun c _ => by rw [hdiff v ∅ (notMem_empty v) hi1 c]), mul_add, mul_sum,
        mul_sum]
      simp_rw [mul_sum]
      rw [sum_comm (s := nb G v), ← sum_add_distrib]
      apply sum_congr rfl; intro c _
      rw [mul_add, mul_add, mul_sum, mul_sum]
      congr 1
      · ring
      · apply sum_congr rfl; intro i _; ring
    rw [h2, cluster_vac hG hx0 v, one_div, inv_mul_eq_div, le_div_iff₀ hs, one_mul] at h1
    have h3 : ∑ i ∈ nb G v, x i * ∑ c, e v c * e i c ≤ sN G x v := by
      apply sum_le_sum; intro i _
      exact mul_le_of_le_one_right (hx0 i) (hdot v i)
    have h4 : ∑ i ∈ nb G v, x i * ∑ c, e v c * e i c = ∑ i ∈ nb G v, x i := by
      change _ = sN G x v
      linarith only [h1, h3, hdot v v]
    refine ⟨?_, ?_⟩
    · change _ = sN G x v at h4
      linarith only [h1, h4, hdot v v]
    · have h5 := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ nb G v) =>
        mul_le_of_le_one_right (hx0 i) (hdot v i))).1 h4
      intro i hi
      have h6 := h5 i hi
      have := (hx i).ne'
      field_simp at h6
      exact h6
  have hedge : ∀ v, ∀ i ∈ nb G v, e i = e v := by
    intro v i hi
    have h0 : ∑ c, (e v c - e i c) ^ 2 = 0 := by
      have h1 : ∑ c, (e v c - e i c) ^ 2 =
          ∑ c, e v c * e v c + ∑ c, e i c * e i c - 2 * ∑ c, e v c * e i c := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        apply sum_congr rfl; intro c _; ring
      rw [h1, (key v).1, (key i).1, (key v).2 i hi]; norm_num
    funext c
    have := (sum_eq_zero_iff_of_nonneg (fun c (_ : c ∈ univ) => sq_nonneg (e v c - e i c))).1 h0 c
      (mem_univ c)
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    linarith only [this]
  refine ⟨fun v => ?_, fun u v huv => (hedge u v (mem_nb.2 (Or.inr huv))).symm, ?_⟩
  · rw [← (key v).1]; apply sum_congr rfl; intro c _; ring
  · intro v J hv hJ c
    have hs : 0 < 1 + sN G x v := add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx0 v)
    have h1 : ∑ i ∈ nb G v, x i * e i c = sN G x v * e v c := by
      rw [sN, sum_mul]; apply sum_congr rfl; intro i hi; rw [hedge v i hi]
    rw [hdiff v J hv hJ c, h1, cluster_vac hG hx0 v]
    field_simp

theorem Rigid.additive {f : Finset V → ι → ℝ} {e : V → ι → ℝ} (h : Rigid f e G) (I : Finset V)
    (hI : Indep G I) (c : ι) : f I c = f ∅ c + ∑ v ∈ I, e v c := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert v J hv ih =>
    have hJ : Indep G J := fun a ha b hb => hI a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    have := h.step v J hv hI c
    rw [sum_insert hv]
    linarith only [this, ih hJ]

theorem rigid_of_additive {f : Finset V → ι → ℝ} {e : V → ι → ℝ} (hu : ∀ v, ∑ c, (e v c) ^ 2 = 1)
    (hedge : ∀ u v, G.Adj u v → e u = e v)
    (hadd : ∀ I, Indep G I → ∀ c, f I c = f ∅ c + ∑ v ∈ I, e v c) : Rigid f e G := by
  refine ⟨hu, hedge, fun v J hv hJ c => ?_⟩
  have hJ' : Indep G J := fun a ha b hb => hJ a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
  have h1 := hadd _ hJ c
  rw [sum_insert hv] at h1
  linarith only [h1, hadd _ hJ' c]

theorem eq_of_rigid {f : Finset V → ι → ℝ} {e : V → ι → ℝ} (hG : Cluster G) (hx : ∀ v, 0 ≤ x v)
    (h : Rigid f e G) : vgf f G x = 0 := by
  have hZ := Z_pos (G := G) hx
  -- the residual is constant, hence zero
  have hconst : ∀ c I, Indep G I →
      f I c - ∑ i, (vac G x i * e i c) * Yi G x i I =
        f ∅ c - ∑ i, (vac G x i * e i c) * Yi G x i ∅ := by
    intro c I
    induction I using Finset.induction_on with
    | empty => intro _; rfl
    | insert v J hv ih =>
      intro hI
      have hJ : Indep G J := fun a ha b hb => hI a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
      have h1 := cluster_diff (x := x) hG e hv hI c
      have hs : 0 < 1 + sN G x v := add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx v)
      have h2 : ∑ i ∈ nb G v, x i * e i c = sN G x v * e v c := by
        rw [sN, sum_mul]; apply sum_congr rfl; intro i hi
        rcases mem_nb.1 hi with rfl | ha
        · rfl
        · rw [h.edge v i ha]
      have h3 : vac G x v * (e v c + sN G x v * e v c) = e v c := by
        rw [cluster_vac hG hx v]; field_simp
      rw [h2, h3] at h1
      linarith only [h1, ih hJ, h.step v J hv hI c]
  have hmean : ∀ c, mf f G x c = f ∅ c - ∑ i, (vac G x i * e i c) * Yi G x i ∅ := by
    intro c
    set k := f ∅ c - ∑ i, (vac G x i * e i c) * Yi G x i ∅ with hk
    have h1 : S G x (fun _ => True) (fun I => f I c) =
        S G x (fun _ => True) (fun I => k * 1 + ∑ i, (vac G x i * e i c) * Yi G x i I) :=
      S_congr (fun _ _ => Iff.rfl) (fun I hI _ => by linarith only [hconst c I hI])
    rw [S_add, S_const_mul, S_sum, ← Z] at h1
    simp_rw [S_const_mul, S_Yi, mul_zero] at h1
    rw [mf, h1, sum_const_zero, add_zero, mul_div_assoc, div_self hZ.ne', mul_one]
  have hres : ∀ c, S G x (fun _ => True) (fun I => (res f e G x (vac G x) c I) ^ 2) = 0 := by
    intro c
    rw [S_def]
    refine sum_eq_zero fun I _ => ?_
    by_cases hI : Indep G I
    · have : res f e G x (vac G x) c I = 0 := by
        rw [res, hmean c]; linarith only [hconst c I hI]
      simp [this]
    · simp [hI]
  have hid := test_identity f e G hx (vac G x)
  rw [sum_eq_zero (fun c _ => hres c)] at hid
  have hsq : ∀ v, ∑ c, e v c * e v c = 1 := fun v => by
    rw [← h.unit v]; apply sum_congr rfl; intro c _; ring
  have hlin : ∑ c, ∑ i, vac G x i * (e i c * S G x (fun _ => True)
      (fun I => f I c * Yi G x i I)) = ∑ i, vac G x i * (x i * Zv G x i) := by
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    have : ∀ c, S G x (fun _ => True) (fun I => f I c * Yi G x i I) =
        e i c * (x i * Zv G x i) := by
      intro c
      rw [S_f_Yi G x (fun I => f I c) i, Zv, S_congr (Q := fun J => Disjoint J (nb G i))
        (g := fun _ => e i c * 1) (fun _ _ => Iff.rfl) (fun J hJ hd => by
          rw [h.step i J (indep_insert hJ hd).1 (indep_insert hJ hd).2 c, mul_one]), S_const_mul]
      ring
    simp_rw [this]
    rw [← mul_sum]
    congr 1
    calc ∑ c, e i c * (e i c * (x i * Zv G x i)) = (∑ c, e i c * e i c) * (x i * Zv G x i) := by
          rw [sum_mul]; apply sum_congr rfl; intro c _; ring
      _ = _ := by rw [hsq i, one_mul]
  have hquad : ∑ c, ∑ i, ∑ j, vac G x i * vac G x j * (e i c * e j c) * Cm G x i j =
      ∑ i, ∑ j, vac G x i * vac G x j * Cm G x i j := by
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    have e1 : ∑ c, vac G x i * vac G x j * (e i c * e j c) * Cm G x i j =
        (vac G x i * vac G x j * Cm G x i j) * ∑ c, e i c * e j c := by
      rw [mul_sum]; apply sum_congr rfl; intro c _; ring
    rw [e1]
    by_cases hij : i = j
    · subst hij; rw [hsq i, mul_one]
    · by_cases ha : G.Adj i j
      · rw [h.edge i j ha, hsq j, mul_one]
      · simp [Cm, hij, ha]
  have hen : energy G x (vac G x) = 0 := by
    unfold energy
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    split_ifs with ha
    · rw [cluster_vac_nb (x := x) hG (mem_nb.2 (Or.inr ha))]; ring
    · rfl
  rw [hlin, hquad, quad_eq, hen] at hid
  have h1 : ∑ i, vac G x i * (x i * Zv G x i) = Z G x * ∑ i, x i * vac G x i ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; rw [vac]; field_simp
  have h2 : ∑ i, vac G x i ^ 2 * (x i * row G x i) = Z G x * ∑ i, x i * vac G x i ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; rw [cluster_row hG]; ring
  rw [h1, h2] at hid
  rw [vgf, cluster_vb hG hx, sub_eq_zero]
  apply mul_left_cancel₀ hZ.ne'
  linarith only [hid]

end cluster
end Stat
end DaviesKangOccupancy
