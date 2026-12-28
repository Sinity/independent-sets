import Scores.Bound

/-!
# Equality in the corrected bound

Equality holds exactly when the score vanishes on every component of the positive support which is
not complete. On complete components the score is arbitrary.
-/

open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) {x : V → ℝ}

/-- the unnormalized right side. -/
def rhs (G : SimpleGraph V) (x c : V → ℝ) : ℝ :=
  Z G x ^ 2 * ∑ i, x i * c i ^ 2 / Ld G x i +
    1 / 2 * ∑ i, ∑ j ∈ nO G i, x i * x j * be G x i j ^ 2 * (c i - c j) ^ 2

/-- the score vanishes at the vertices of induced paths of positive activity. -/
def Van (G : SimpleGraph V) (x c : V → ℝ) : Prop :=
  ∀ u v t, 0 < x u → 0 < x v → 0 < x t → G.Adj u v → G.Adj v t → u ≠ t → ¬ G.Adj u t →
    c u = 0 ∧ c v = 0

theorem Ld_ge_Ls (hx : ∀ v, 0 ≤ x v) (i : V) : Ls G x i ≤ Ld G x i := by
  have := Ls_gap G hx i
  have := mul_nonneg (H_pos G hx i).le (sub_nonneg.2 (Md_le G hx i))
  linarith

theorem Ld_pos (hx : ∀ v, 0 ≤ x v) (i : V) : 0 < Ld G x i :=
  (Ls_pos G hx i).trans_le (Ld_ge_Ls G hx i)

theorem term_le (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) (i : V) :
    x i * c i ^ 2 / Ld G x i ≤ x i * c i ^ 2 / Ls G x i :=
  div_le_div_of_nonneg_left (mul_nonneg (hx i) (sq_nonneg _)) (Ls_pos G hx i) (Ld_ge_Ls G hx i)

/-- **The corrected bound**, unnormalized. -/
theorem rhs_le (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) : rhs G x c ≤ uvar G x c := by
  have h1 := core G hx c
  have h2 : 0 ≤ ∑ i, x i * Df G x (fun v => Z G x * c v / Ls G x v) i :=
    sum_nonneg fun i _ => mul_nonneg (hx i) (Df_nonneg G hx _ i)
  have h3 := mul_le_mul_of_nonneg_left (sum_le_sum fun i (_ : i ∈ univ) => term_le G hx c i)
    (sq_nonneg (Z G x))
  rw [rhs]; linarith

theorem van_of_eq (hx : ∀ v, 0 ≤ x v) {c : V → ℝ} (h : uvar G x c = rhs G x c) : Van G x c := by
  intro u v t hu hv ht huv hvt hut hn
  set z : V → ℝ := fun v => Z G x * c v / Ls G x v with hz
  have hZ := Z_pos (G := G) hx
  have h1 := core G hx c
  have hD : 0 ≤ ∑ i, x i * Df G x z i :=
    sum_nonneg fun i _ => mul_nonneg (hx i) (Df_nonneg G hx _ i)
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => term_le G hx c i
  rw [h, rhs] at h1
  have hs : ∑ i, x i * c i ^ 2 / Ls G x i ≤ ∑ i, x i * c i ^ 2 / Ld G x i :=
    le_of_mul_le_mul_left (by linarith) (pow_pos hZ 2)
  have hseq := (sum_eq_sum_iff_of_le fun i _ => term_le G hx c i).1 (le_antisymm h3 hs) u (mem_univ u)
  have hD0 : ∑ i, x i * Df G x z i = 0 := by
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg (Z G x))
    exact le_antisymm (by linarith) hD
  have hDu := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hx i) (Df_nonneg G hx z i)).1 hD0 u (mem_univ u)
  obtain ⟨hMo, hMd⟩ := Md_lt G hx huv hvt hut hn hv ht
  have hlt : Ls G x u < Ld G x u := by
    have := Ls_gap G hx u
    have := mul_pos (H_pos G hx u) (sub_pos.2 hMd)
    linarith
  have hcu : c u = 0 := by
    by_contra hc
    have : 0 < x u * c u ^ 2 := mul_pos hu (by positivity)
    have := div_lt_div_of_pos_left this (Ls_pos G hx u) hlt
    exact this.ne hseq
  refine ⟨hcu, ?_⟩
  have hzu : z u = 0 := by simp [hz, hcu]
  have h4 := Df_lower G hx hzu huv
  have h5 : Df G x z u = 0 := (mul_eq_zero.1 hDu).resolve_left hu.ne'
  rw [h5] at h4
  have h6 : z v = 0 := by
    by_contra hne
    have : 0 < Mo G x u v * z v ^ 2 := mul_pos hMo (by positivity)
    linarith
  simp only [hz] at h6
  have := (div_eq_zero_iff.1 h6).resolve_right (Ls_pos G hx v).ne'
  exact (mul_eq_zero.1 this).resolve_left hZ.ne'

/-! ### the converse -/

/-- on the support, `N[v]` is a complete component. -/
def Cmp (G : SimpleGraph V) (x : V → ℝ) (v : V) : Prop :=
  ∀ u ∈ nb G v, 0 < x u → ∀ t, 0 < x t → (t ∈ nb G u ↔ t ∈ nb G v)

theorem cmp_of_van {c : V → ℝ} (h : Van G x c) {v : V} (hv : 0 < x v) (hc : c v ≠ 0) :
    Cmp G x v := by
  intro u hu hxu t ht
  rcases mem_nb.1 hu with rfl | hvu
  · rfl
  constructor
  · intro htu
    by_contra hn
    rw [mem_nb, not_or] at hn
    rcases mem_nb.1 htu with rfl | hut
    · exact hn.2 hvu
    · exact hc (h v u t hv hxu ht hvu hut (Ne.symm hn.1) hn.2).1
  · intro htv
    by_contra hn
    rw [mem_nb, not_or] at hn
    rcases mem_nb.1 htv with rfl | hvt
    · exact hn.2 hvu.symm
    · exact hc (h u v t hxu hv ht hvu.symm hvt (Ne.symm hn.1) hn.2).2

theorem S_supp {P Q : Finset V → Prop} {f g : Finset V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (h : ∀ I, Indep G I → (∀ v ∈ I, 0 < x v) → (P I ↔ Q I))
    (hf : ∀ I, Indep G I → (∀ v ∈ I, 0 < x v) → P I → f I = g I) : S G x P f = S G x Q g := by
  rw [S_def, S_def]
  apply sum_congr rfl
  intro I _
  by_cases hI : Indep G I
  · by_cases hp : ∀ v ∈ I, 0 < x v
    · by_cases hP : P I
      · simp [hI, hP, (h I hI hp).1 hP, hf I hI hp hP]
      · have hQ : ¬ Q I := fun hq => hP ((h I hI hp).2 hq)
        simp [hP, hQ]
    · push Not at hp
      obtain ⟨v, hv, h0⟩ := hp
      have : wt x I = 0 := prod_eq_zero hv (le_antisymm h0 (hx v))
      simp [this]
  · simp [hI]

theorem wt_zero (hx : ∀ v, 0 ≤ x v) {I : Finset V} {v : V} (hv : v ∈ I) (h : ¬ 0 < x v) :
    wt x I = 0 := prod_eq_zero hv (le_antisymm (not_lt.1 h) (hx v))

section
variable {G}
variable {v : V} (hx : ∀ v, 0 ≤ x v) (hC : Cmp G x v)
include hx hC

theorem Cmp.disj {u : V} (hu : u ∈ nb G v) (hxu : 0 < x u) (f : Finset V → ℝ) :
    S G x (fun J => Disjoint J (nb G u)) f = S G x (fun J => Disjoint J (nb G v)) f := by
  refine S_supp G hx (fun I _ hp => ?_) (fun _ _ _ _ => rfl)
  rw [disjoint_left, disjoint_left]
  exact forall₂_congr fun a ha => not_congr (hC u hu hxu a (hp a ha))

theorem Cmp.be {u : V} (hu : u ∈ nb G v) (hxu : 0 < x u) :
    DaviesKangOccupancy.be G x v u = Zv G x v := by
  refine S_supp G hx (fun I _ hp => ?_) (fun _ _ _ _ => rfl)
  rw [disjoint_union_right]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [disjoint_left] at h ⊢
  exact fun a ha hau => h ha ((hC u hu hxu a (hp a ha)).1 hau)

theorem Cmp.decomp (φ : Finset V → ℝ) :
    S G x (fun _ => True) φ = S G x (fun J => Disjoint J (nb G v)) φ +
      ∑ u ∈ nb G v, x u * S G x (fun J => Disjoint J (nb G v)) (fun J => φ (insert u J)) := by
  have h1 : ∑ u ∈ nb G v, x u * S G x (fun J => Disjoint J (nb G v)) (fun J => φ (insert u J)) =
      ∑ u ∈ nb G v, S G x (fun I => u ∈ I) φ := by
    refine sum_congr rfl fun u hu => ?_
    have := S_insert G x (fun _ => True) φ u
    simp only [true_and, and_true] at this
    rw [this]
    rcases (hx u).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · rw [hC.disj hx hu h0]
  rw [h1, S_split G x _ φ (fun I => ¬ Disjoint I (nb G v))]
  congr 1
  · exact S_congr (fun I _ => by simp) (fun _ _ _ => rfl)
  · simp only [S_def]
    rw [sum_comm]
    refine sum_congr rfl fun I _ => ?_
    by_cases hI : Indep G I
    · by_cases hp : ∀ a ∈ I, 0 < x a
      · by_cases hd : Disjoint I (nb G v)
        · rw [ite_eq_right (by simp [hd]), sum_eq_zero]
          intro u hu
          rw [ite_eq_right]
          exact fun h => disjoint_left.1 hd h.2 hu
        · rw [ite_eq_left ⟨hI, trivial, hd⟩]
          obtain ⟨u, huI, hu⟩ := not_disjoint_iff.1 hd
          rw [sum_eq_single_of_mem u hu, ite_eq_left ⟨hI, huI⟩]
          intro b hb hbu
          rw [ite_eq_right]
          rintro ⟨_, hbI⟩
          have := (hC u hu (hp u huI) b (hp b hbI)).2 hb
          exact hI u huI b hbI ((mem_nb.1 this).resolve_left hbu)
      · push Not at hp
        obtain ⟨a, ha, h0⟩ := hp
        simp [wt_zero hx ha (not_lt.2 h0)]
    · simp [hI]

theorem Cmp.Z_eq : Z G x = (1 + sN G x v) * Zv G x v := by
  rw [Z, hC.decomp hx, sN, ← Zv, ← sum_mul]; ring

theorem Cmp.F_eq (c : V → ℝ) : S G x (fun _ => True) (fun I => ∑ a ∈ I, c a) =
    (1 + sN G x v) * S G x (fun J => Disjoint J (nb G v)) (fun I => ∑ a ∈ I, c a) +
      Zv G x v * ∑ u ∈ nb G v, x u * c u := by
  rw [hC.decomp hx]
  have : ∀ u ∈ nb G v, x u * S G x (fun J => Disjoint J (nb G v))
      (fun J => ∑ a ∈ insert u J, c a) =
      x u * S G x (fun J => Disjoint J (nb G v)) (fun I => ∑ a ∈ I, c a) +
        Zv G x v * (x u * c u) := by
    intro u hu
    rw [S_congr (fun _ _ => Iff.rfl) (fun J _ hJ => sum_insert (f := c)
      (fun h => disjoint_left.1 hJ h hu)), S_add]
    have := S_const_mul G x (fun J => Disjoint J (nb G v)) (fun _ => 1) (c u)
    simp only [mul_one] at this
    rw [this, ← Zv]; ring
  rw [sum_congr rfl this, sum_add_distrib, ← sum_mul, ← mul_sum, sN]
  ring

theorem Cmp.zero_of_pair {T : Finset V} (hT : T ⊆ nb G v) (hi : Indep G T) (h2 : 2 ≤ T.card) :
    wt x T = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < T.card by omega)
  by_cases h0 : 0 < x a
  · by_cases h1 : 0 < x b
    · have := (hC a (hT ha) h0 b h1).2 (hT hb)
      exact (hi a ha b hb ((mem_nb.1 this).resolve_left (Ne.symm hab))).elim
    · exact wt_zero hx hb h1
  · exact wt_zero hx ha h0

theorem Cmp.Ld_eq : Ld G x v = (1 + sN G x v) ^ 2 := by
  have h1 : Rw G x v = 0 := sum_eq_zero fun T hT => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hT
    exact hC.zero_of_pair hx ((mem_fam.1 h1).1.trans (erase_subset _ _)) (mem_fam.1 h1).2 h2
  have h2 : ∑ j ∈ nO G v, x j * (1 + sN G x j) * (1 - 1 / Ww G x v j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rcases (hx j).eq_or_lt with h0 | h0
    · rw [← h0]; ring
    · have : Ww G x v j = 1 := by
        rw [Ww, sum_eq_single_of_mem ∅ (mem_fam.2 ⟨empty_subset _, indep_empty G⟩)]
        · simp [wt]
        · intro T hT hne
          obtain ⟨t, ht⟩ := ne_empty_iff_nonempty.1 hne
          have := mem_sdiff.1 ((mem_fam.1 hT).1 ht)
          refine wt_zero hx ht fun h => this.2 ?_
          exact (hC j (erase_subset _ _ hj) h0 t h).2 (erase_subset _ _ this.1)
      rw [this]; norm_num
  rw [Ld, h1, h2]; ring
end

theorem eq_of_van (hx : ∀ v, 0 ≤ x v) {c : V → ℝ} (h : Van G x c) : uvar G x c = rhs G x c := by
  have hc : ∀ v, x v = 0 ∨ c v = 0 ∨ Cmp G x v := by
    intro v
    rcases (hx v).eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · by_cases hcv : c v = 0
      · exact Or.inr (Or.inl hcv)
      · exact Or.inr (Or.inr (cmp_of_van G h h0 hcv))
  let f : Finset V → ℝ := fun I => ∑ a ∈ I, c a
  set F := S G x (fun _ => True) f with hF
  have mem : ∀ (v : V) (φ : Finset V → ℝ),
      S G x (fun _ => True) (fun I => if v ∈ I then φ I else 0) =
        x v * S G x (fun J => Disjoint J (nb G v)) (fun J => φ (insert v J)) := by
    intro v φ
    rw [S_ite' G x (fun I => v ∈ I)]
    have := S_insert G x (fun _ => True) φ v
    simpa only [true_and, and_true] using this
  have m1 : F = ∑ v, c v * (x v * Zv G x v) := by
    have : ∀ I : Finset V, f I = ∑ v, c v * (if v ∈ I then (1 : ℝ) else 0) := by
      intro I; simp [f, sum_ite_mem]
    rw [hF, S_congr (fun _ _ => Iff.rfl) (fun I _ _ => this I), S_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [S_const_mul, mem v (fun _ => 1)]; rfl
  have m2 : S G x (fun _ => True) (fun I => f I ^ 2) =
      ∑ v, c v * (x v * (S G x (fun J => Disjoint J (nb G v)) f + c v * Zv G x v)) := by
    have : ∀ I : Finset V, f I ^ 2 = ∑ v, c v * (if v ∈ I then f I else 0) := by
      intro I
      have e : f I ^ 2 = (∑ v ∈ I, c v) * f I := by rw [sq]
      rw [e, sum_mul]
      simp [sum_ite_mem]
    rw [S_congr (fun _ _ => Iff.rfl) (fun I _ _ => this I), S_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [S_const_mul, mem v f]
    congr 2
    rw [S_congr (g := fun J => f J + c v * 1) (fun _ _ => Iff.rfl) (fun J _ hJ => by
      have : v ∉ J := fun h => disjoint_left.1 hJ h (self_mem_nb G v)
      simp only [f]; rw [sum_insert this]; ring), S_add, S_const_mul]
    rfl
  -- one vertex
  have per : ∀ v, Z G x * (c v * (x v * (S G x (fun J => Disjoint J (nb G v)) f +
      c v * Zv G x v))) = F * (c v * (x v * Zv G x v)) + x v * Zv G x v ^ 2 * c v ^ 2 +
      ∑ u ∈ nO G v, x v * x u * be G x v u ^ 2 * (c v * (c v - c u)) := by
    intro v
    rcases hc v with h0 | h0 | hC
    · simp [h0]
    · simp [h0]
    · have hs : ∑ u ∈ nO G v, x v * x u * be G x v u ^ 2 * (c v * (c v - c u)) =
          x v * Zv G x v ^ 2 * c v * (c v * sN G x v - ∑ u ∈ nb G v, x u * c u) := by
        have e : ∑ u ∈ nO G v, x v * x u * be G x v u ^ 2 * (c v * (c v - c u)) =
            ∑ u ∈ nb G v, x v * Zv G x v ^ 2 * c v * (c v * x u - x u * c u) := by
          rw [nO, ← add_sum_erase _ _ (self_mem_nb G v)]
          have : x v * Zv G x v ^ 2 * c v * (c v * x v - x v * c v) = 0 := by ring
          rw [this, zero_add]
          refine sum_congr rfl fun u hu => ?_
          rcases (hx u).eq_or_lt with h0 | h0
          · rw [← h0]; ring
          · rw [hC.be hx (erase_subset _ _ hu) h0]; ring
        rw [e, ← mul_sum, sum_sub_distrib, ← mul_sum, sN]
      have hF' : F = _ := hC.F_eq hx c
      rw [hs, hF', hC.Z_eq hx]
      ring
  have hsym : ∑ i, ∑ j ∈ nO G i, x i * x j * be G x i j ^ 2 * (c i * (c i - c j)) =
      1 / 2 * ∑ i, ∑ j ∈ nO G i, x i * x j * be G x i j ^ 2 * (c i - c j) ^ 2 := by
    have e1 := sum_swap G fun i j => x i * x j * be G x i j ^ 2 * (c i * (c i - c j))
    have e2 : ∑ i, ∑ j ∈ nO G i, x i * x j * be G x i j ^ 2 * (c i - c j) ^ 2 =
        ∑ i, ∑ j ∈ nO G i, x i * x j * be G x i j ^ 2 * (c i * (c i - c j)) +
          ∑ i, ∑ j ∈ nO G i, x j * x i * be G x j i ^ 2 * (c j * (c j - c i)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [be_comm G x j i]; ring
    rw [e2, ← e1]; ring
  have hL : Z G x ^ 2 * ∑ i, x i * c i ^ 2 / Ld G x i = ∑ v, x v * Zv G x v ^ 2 * c v ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rcases hc v with h0 | h0 | hC
    · simp [h0]
    · simp [h0]
    · rw [hC.Ld_eq hx, hC.Z_eq hx]
      have := (H_pos G hx v).ne'
      field_simp
  have hu : uvar G x c = Z G x * S G x (fun _ => True) (fun I => f I ^ 2) - F ^ 2 := rfl
  rw [hu, m2, mul_sum, sum_congr rfl (fun v _ => per v), sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← m1, hsym, rhs, hL]
  ring

theorem uvar_eq_iff (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) :
    uvar G x c = rhs G x c ↔ Van G x c :=
  ⟨van_of_eq G hx, eq_of_van G hx⟩

end DaviesKangOccupancy
