/-
Adapted from the Davies-Kang occupancy proofs by Cinna Davis and OpenAI Codex
(1337isnot1337/solved-conjectures at 7321bdbfad2d8114b73205d94ea99c337c31c0aa, MIT license,
see LICENSE.upstream in the repository root) and from this repository's variance proof.
-/
import Statistics.Local

/-!
# The test-function argument

For weights `a` put `res = f - E f - ∑ a_i Y_i e_i`, where `Y_i = 1{i ∈ I} - x_i 1{I ∩ N[i] = ∅}`
has mean zero. `test_identity` expands `E |res|²` exactly. The lower bounds, their equality cases
and the sharper form with `Pr(|I ∩ N[i]| ≤ 1)` all come from this one identity.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V] {ι : Type} [Fintype ι]
namespace Stat

omit [Fintype ι] in
theorem S_f_Yi (G : SimpleGraph V) (x : V → ℝ) (g : Finset V → ℝ) (i : V) :
    S G x (fun _ => True) (fun I => g I * Yi G x i I) =
      x i * S G x (fun J => Disjoint J (nb G i)) (fun J => g (insert i J) - g J) := by
  have e : S G x (fun _ => True) (fun I => g I * Yi G x i I) =
      S G x (fun I => True ∧ i ∈ I) g -
        x i * S G x (fun J => Disjoint J (nb G i)) g := by
    simp only [S_def, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro I _
    simp only [Yi]
    by_cases h1 : Indep G I <;> by_cases h2 : i ∈ I <;> by_cases h5 : Disjoint I (nb G i) <;>
      simp [h1, h2, h5] <;> ring
  rw [e, S_insert, S_sub]
  have e2 : S G x (fun J => Disjoint J (nb G i) ∧ True) (fun J => g (insert i J)) =
      S G x (fun J => Disjoint J (nb G i)) (fun J => g (insert i J)) :=
    S_congr (fun _ _ => by simp) (fun _ _ _ => rfl)
  rw [e2]; ring

theorem indep_insert {G : SimpleGraph V} {J : Finset V} {i : V} (hJ : Indep G J)
    (hd : Disjoint J (nb G i)) : i ∉ J ∧ Indep G (insert i J) := by
  have hn : ∀ u ∈ J, ¬ G.Adj i u := fun u hu h =>
    disjoint_left.1 hd hu (mem_nb.2 (Or.inr h))
  refine ⟨fun h => disjoint_left.1 hd h (self_mem_nb G i), ?_⟩
  intro u hu v hv huv
  rw [mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact G.irrefl huv
  · exact hn v hv huv
  · exact hn u hu huv.symm
  · exact hJ u hu v hv huv

/-- `(1+x_i) Z_i + ∑_{j~i} x_j Z_{ij}`, the weight of `|I ∩ N[i]| ≤ 1` (see `row_eq`). -/
def row (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  (1 + x i) * Zv G x i + ∑ j, (if G.Adj i j then x j * Zij G x i j else 0)

/-- insertion of `v` moves `f` by at least `g v` in the direction `e v`. -/
def IncBy (f : Finset V → ι → ℝ) (e : V → ι → ℝ) (g : V → ℝ) (G : SimpleGraph V) : Prop :=
  ∀ v J, v ∉ J → Indep G (insert v J) → g v ≤ ∑ c, e v c * (f (insert v J) c - f J c)

/-- coordinate `c` of the residual. -/
def res (f : Finset V → ι → ℝ) (e : V → ι → ℝ) (G : SimpleGraph V) (x : V → ℝ) (a : V → ℝ)
    (c : ι) (I : Finset V) : ℝ :=
  f I c - mf f G x c - ∑ i, (a i * e i c) * Yi G x i I

/-- the differences of the weights across edges. -/
def energy (G : SimpleGraph V) (x a : V → ℝ) : ℝ :=
  ∑ i, ∑ j, (if G.Adj i j then x i * x j * Zij G x i j * (a i - a j) ^ 2 else 0)

theorem test_identity (f : Finset V → ι → ℝ) (e : V → ι → ℝ) (G : SimpleGraph V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (a : V → ℝ) :
    ∑ c, S G x (fun _ => True) (fun I => (res f e G x a c I) ^ 2) =
      Z G x * varf f G x -
      2 * ∑ c, ∑ i, a i * (e i c * S G x (fun _ => True) (fun I => f I c * Yi G x i I)) +
      ∑ c, ∑ i, ∑ j, a i * a j * (e i c * e j c) * Cm G x i j := by
  have hZ := Z_pos (G := G) hx
  have coord : ∀ c, S G x (fun _ => True) (fun I => (res f e G x a c I) ^ 2) =
      Z G x * (S G x (fun _ => True) (fun I => (f I c)^2) / Z G x - (mf f G x c)^2) -
      2 * ∑ i, a i * (e i c * S G x (fun _ => True) (fun I => f I c * Yi G x i I)) +
      ∑ i, ∑ j, a i * a j * (e i c * e j c) * Cm G x i j := by
    intro c
    set m := mf f G x c with hm
    have pt : ∀ I : Finset V, (res f e G x a c I) ^ 2 =
        (f I c) ^ 2 + (-(2 * m)) * (f I c) + m ^ 2 * 1
          + ∑ i, (-(2 * (a i * e i c))) * (f I c * Yi G x i I - m * Yi G x i I)
          + ∑ i, ∑ j, ((a i * e i c) * (a j * e j c)) * (Yi G x i I * Yi G x j I) := by
      intro I
      have h1 : (∑ i, (a i * e i c) * Yi G x i I) ^ 2 =
          ∑ i, ∑ j, ((a i * e i c) * (a j * e j c)) * (Yi G x i I * Yi G x j I) := by
        rw [sq, sum_mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
      have h2 : ∑ i, (-(2 * (a i * e i c))) * (f I c * Yi G x i I - m * Yi G x i I) =
          -2 * (f I c - m) * ∑ i, (a i * e i c) * Yi G x i I := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      rw [h2, ← h1, res, ← hm]
      ring
    have h0 := S_congr (G := G) (x := x) (P := fun _ => True) (Q := fun _ => True)
      (fun _ _ => Iff.rfl) (fun I _ _ => pt I)
    generalize S G x (fun _ => True) (fun I => (res f e G x a c I) ^ 2) = L at h0 ⊢
    rw [S_add, S_add, S_add, S_add, S_const_mul, S_const_mul, S_sum, S_sum] at h0
    simp_rw [S_sum, S_const_mul, S_sub, S_const_mul, S_Yi, S_Yi_Yi] at h0
    rw [← Z] at h0
    have h3 : S G x (fun _ => True) (fun I => f I c) = m * Z G x := by
      rw [hm, mf, div_mul_cancel₀ _ hZ.ne']
    rw [h3] at h0
    have h4 : ∑ i, -(2 * (a i * e i c)) *
        (S G x (fun _ => True) (fun I => f I c * Yi G x i I) - m * 0) =
        -(2 * ∑ i, a i * (e i c * S G x (fun _ => True) (fun I => f I c * Yi G x i I))) := by
      rw [mul_sum, ← sum_neg_distrib]; apply sum_congr rfl; intro i _; ring
    have h5 : ∑ i, ∑ j, a i * e i c * (a j * e j c) * Cm G x i j =
        ∑ i, ∑ j, a i * a j * (e i c * e j c) * Cm G x i j := by
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    rw [h4, h5] at h0
    rw [h0]
    field_simp
    ring
  rw [sum_congr rfl (fun c _ => coord c), sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rfl

theorem quad_eq (G : SimpleGraph V) (x a : V → ℝ) :
    ∑ i, ∑ j, a i * a j * Cm G x i j =
      ∑ i, a i ^ 2 * (x i * row G x i) - (1 / 2) * energy G x a := by
  unfold row energy
  have e1 : ∀ i j, a i * a j * Cm G x i j =
      (if i = j then a i ^ 2 * (x i * (1 + x i) * Zv G x i) else 0) +
      (if G.Adj i j then (a i ^ 2 + a j ^ 2) / 2 * (x i * x j * Zij G x i j) else 0) -
      (1 / 2) * (if G.Adj i j then x i * x j * Zij G x i j * (a i - a j) ^ 2 else 0) := by
    intro i j
    rw [Cm]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (G.irrefl), ite_eq_right (G.irrefl)]; ring
    · by_cases ha' : G.Adj i j
      · simp [h, ha']; ring
      · simp [h, ha']
  simp_rw [e1, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  simp_rw [← mul_sum]
  have sym : ∑ i, ∑ j, (if G.Adj i j then (a i ^ 2 + a j ^ 2) / 2 * (x i * x j * Zij G x i j)
      else 0) = ∑ i, ∑ j, (if G.Adj i j then a i ^ 2 * (x i * x j * Zij G x i j) else 0) := by
    have s1 : ∑ i, ∑ j, (if G.Adj i j then a j ^ 2 * (x i * x j * Zij G x i j) else 0) =
        ∑ i, ∑ j, (if G.Adj i j then a i ^ 2 * (x i * x j * Zij G x i j) else 0) := by
      rw [sum_comm]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      by_cases h : G.Adj i j
      · rw [ite_eq_left h, ite_eq_left h.symm, Zij_comm G x i j]; ring
      · have : ¬ G.Adj j i := fun h' => h h'.symm
        simp [h, this]
    have s2 : ∑ i, ∑ j, (if G.Adj i j then (a i ^ 2 + a j ^ 2) / 2 * (x i * x j * Zij G x i j)
        else 0) = (1 / 2) * (∑ i, ∑ j, (if G.Adj i j then a i ^ 2 * (x i * x j * Zij G x i j)
        else 0) + ∑ i, ∑ j, (if G.Adj i j then a j ^ 2 * (x i * x j * Zij G x i j) else 0)) := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl; intro i _
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl; intro j _
      split_ifs <;> ring
    rw [s2, s1]; ring
  rw [sym, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [mul_add, mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl; intro j _; split_ifs <;> ring

theorem energy_nonneg (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (a : V → ℝ) :
    0 ≤ energy G x a := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  have h2 : 0 ≤ Zij G x i j := S_nonneg hx (fun _ _ _ => zero_le_one)
  have := hx i; have := hx j
  split_ifs <;> positivity

omit [Fintype ι] in
theorem res_nonneg (f : Finset V → ι → ℝ) (e : V → ι → ℝ) (G : SimpleGraph V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (a : V → ℝ) (c : ι) :
    0 ≤ S G x (fun _ => True) (fun I => (res f e G x a c I) ^ 2) :=
  S_nonneg hx (fun _ _ _ => sq_nonneg _)

/-- The test-function bound, keeping the residual and the edge terms. -/
theorem test_lower {f : Finset V → ι → ℝ} {e : V → ι → ℝ} {g : V → ℝ} (G : SimpleGraph V)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (he : ∀ v, ∑ c, (e v c)^2 ≤ 1) (hf : IncBy f e g G)
    (a : V → ℝ) (ha0 : ∀ i, 0 ≤ a i) :
    ∑ c, S G x (fun _ => True) (fun I => (res f e G x a c I) ^ 2) + (1 / 2) * energy G x a +
      2 * ∑ i, a i * (g i * (x i * Zv G x i)) - ∑ i, a i ^ 2 * (x i * row G x i) ≤
      Z G x * varf f G x := by
  have hC : ∀ i j, 0 ≤ Cm G x i j := by
    intro i j
    have h1 : 0 ≤ Zv G x i := S_nonneg hx (fun _ _ _ => zero_le_one)
    have h2 : 0 ≤ Zij G x i j := S_nonneg hx (fun _ _ _ => zero_le_one)
    have := hx i; have := hx j
    unfold Cm; split_ifs <;> positivity
  have hins : ∀ i, g i * (x i * Zv G x i) ≤
      ∑ c, e i c * S G x (fun _ => True) (fun I => f I c * Yi G x i I) := by
    intro i
    have e1 : ∑ c, e i c * S G x (fun _ => True) (fun I => f I c * Yi G x i I) =
        x i * S G x (fun J => Disjoint J (nb G i))
          (fun J => ∑ c, e i c * (f (insert i J) c - f J c)) := by
      rw [S_sum, mul_sum]
      apply sum_congr rfl
      intro c _
      rw [S_f_Yi G x (fun I => f I c) i, S_const_mul]; ring
    rw [e1]
    have h2 : g i * Zv G x i ≤ S G x (fun J => Disjoint J (nb G i))
        (fun J => ∑ c, e i c * (f (insert i J) c - f J c)) := by
      rw [Zv, ← S_const_mul]
      exact S_mono hx (fun J hJ hd => by
        simpa using hf i J (indep_insert hJ hd).1 (indep_insert hJ hd).2)
    calc g i * (x i * Zv G x i) = x i * (g i * Zv G x i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (hx i)
  have hlin1 : ∑ i, a i * (g i * (x i * Zv G x i)) ≤
      ∑ c, ∑ i, a i * (e i c * S G x (fun _ => True) (fun I => f I c * Yi G x i I)) := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hins i) (ha0 i)
  have hdir : ∀ i j, ∑ c, e i c * e j c ≤ 1 := by
    intro i j
    have h : ∑ c, e i c * e j c ≤ ∑ c, ((e i c)^2 + (e j c)^2) / 2 := by
      apply sum_le_sum; intro c _; nlinarith only [sq_nonneg (e i c - e j c)]
    rw [← sum_div, sum_add_distrib] at h
    linarith only [h, he i, he j]
  have hquad1 : ∑ c, ∑ i, ∑ j, a i * a j * (e i c * e j c) * Cm G x i j ≤
      ∑ i, ∑ j, a i * a j * Cm G x i j := by
    rw [sum_comm]
    apply sum_le_sum; intro i _
    rw [sum_comm]
    apply sum_le_sum; intro j _
    have e1 : ∑ c, a i * a j * (e i c * e j c) * Cm G x i j =
        (a i * a j * Cm G x i j) * ∑ c, e i c * e j c := by
      rw [mul_sum]; apply sum_congr rfl; intro c _; ring
    rw [e1]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (ha0 i) (ha0 j)) (hC i j)) (hdir i j)
  rw [quad_eq] at hquad1
  have total := test_identity f e G hx a
  linarith only [total, hlin1, hquad1]

omit [Fintype V] in
theorem inc_iff_incBy (f : Finset V → ι → ℝ) (e : V → ι → ℝ) (G : SimpleGraph V) :
    Inc f e G ↔ IncBy f e (fun _ => 1) G := Iff.rfl

theorem row_le_Z (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (i : V) :
    row G x i ≤ Z G x := row_le G hx i

/-- Unit insertions, with the vacancy probabilities as weights. -/
theorem varf_lower {f : Finset V → ι → ℝ} {e : V → ι → ℝ} (G : SimpleGraph V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (he : ∀ v, ∑ c, (e v c)^2 ≤ 1) (hf : Inc f e G) :
    ∑ c, S G x (fun _ => True) (fun I => (res f e G x (vac G x) c I) ^ 2) +
      Z G x * (∑ i, x i * vac G x i ^ 2) + (1 / 2) * energy G x (vac G x) ≤
      Z G x * varf f G x := by
  have hZ := Z_pos (G := G) hx
  have h := test_lower G hx he hf (vac G x)
    (fun i => div_nonneg (S_nonneg hx (fun _ _ _ => zero_le_one)) hZ.le)
  have h1 : ∑ i, vac G x i * (1 * (x i * Zv G x i)) = Z G x * ∑ i, x i * vac G x i ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; rw [vac]; field_simp
  have h2 : ∑ i, vac G x i ^ 2 * (x i * row G x i) ≤ Z G x * ∑ i, x i * vac G x i ^ 2 := by
    rw [mul_sum]; apply sum_le_sum; intro i _
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (row_le_Z G hx i) (hx i))
      (sq_nonneg (vac G x i))
    linarith only [this]
  rw [h1] at h
  linarith only [h, h2]

/-- At an ordered graph the gap is nonnegative, and positive as soon as there is a noncluster. -/
theorem ordered_gap {f : Finset V → ι → ℝ} {e : V → ι → ℝ} {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ v, 0 < x v) (he : ∀ v, ∑ c, (e v c)^2 ≤ 1) (hf : Inc f e G)
    (hE : ∀ i j, G.Adj i j → vac G x i ≠ vac G x j)
    (hB : ∀ i j k, G.Adj i j → G.Adj j k → i ≠ k → vac G x i < vac G x j →
      vac G x j < vac G x k → False) :
    0 ≤ vgf f G x ∧ (¬ Cluster G → 0 < vgf f G x) := by
  have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
  -- (4) the bipartition
  set U := univ.filter (fun i => ∀ j, G.Adj i j → vac G x j < vac G x i) with hU_def
  have hord : ∀ i j, G.Adj i j → i ∈ U → vac G x j < vac G x i := by
    intro i j hij hi
    rw [hU_def, mem_filter] at hi
    exact hi.2 j hij
  have hU : ∀ i j, G.Adj i j → (i ∈ U ↔ j ∉ U) := by
    intro i j hij
    constructor
    · intro hi hj
      have := hord i j hij hi
      have := hord j i hij.symm hj
      linarith
    · intro hj
      rw [hU_def, mem_filter] at hj ⊢
      push Not at hj
      obtain ⟨k, hjk, hk⟩ := hj (mem_univ j)
      have hk' : vac G x j < vac G x k := lt_of_le_of_ne hk (hE j k hjk)
      have hji : vac G x j < vac G x i := by
        rcases lt_or_gt_of_ne (hE i j hij) with h | h
        · exfalso
          refine hB i j k hij hjk ?_ h hk'
          rintro rfl; linarith
        · exact h
      refine ⟨mem_univ i, fun l hil => ?_⟩
      rcases lt_or_gt_of_ne (hE i l hil) with h | h
      · exfalso
        refine hB j i l hij.symm hil ?_ hji h
        rintro rfl; linarith
      · exact h
  -- (6) the variance lower bound
  have hZ := Z_pos (G := G) hx0
  have hvar_low := varf_lower G hx0 he hf
  have hterm : ∀ i j, 0 ≤ (if G.Adj i j then
      x i * x j * Zij G x i j * (vac G x i - vac G x j) ^ 2 else 0) := by
    intro i j
    split_ifs
    · have : 0 ≤ Zij G x i j := S_nonneg hx0 (fun _ _ _ => zero_le_one)
      have := hx0 i; have := hx0 j; positivity
    · exact le_refl 0
  have hres : 0 ≤ ∑ c, S G x (fun _ => True) (fun I => (res f e G x (vac G x) c I) ^ 2) :=
    sum_nonneg fun c _ => res_nonneg f e G hx0 _ c
  unfold energy at hvar_low
  have hD0 : 0 ≤ ∑ i, ∑ j, (if G.Adj i j then
      x i * x j * Zij G x i j * (vac G x i - vac G x j) ^ 2 else 0) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hterm i j
  have hsq : vb G x ≤ ∑ i, x i * vac G x i ^ 2 := by
    refine le_of_eq_of_le ?_ (squares_comparison G hx U hU hord)
    unfold vb
    apply sum_congr rfl
    intro v _
    rw [one_div_pow, ← div_eq_mul_one_div]
  refine ⟨?_, fun hnc => ?_⟩
  · have : ∑ i, x i * vac G x i ^ 2 ≤ varf f G x := by
      apply le_of_mul_le_mul_left _ hZ
      linarith only [hvar_low, hD0, hres]
    exact sub_nonneg.mpr (hsq.trans this)
  · obtain ⟨u0, v0, hedge⟩ : ∃ u v, G.Adj u v := by
      by_contra h
      push Not at h
      exact hnc (fun u v _ huv _ _ => (h u v huv).elim)
    have hD : 0 < ∑ i, ∑ j, (if G.Adj i j then
        x i * x j * Zij G x i j * (vac G x i - vac G x j) ^ 2 else 0) := by
      apply sum_pos' (fun i _ => sum_nonneg (fun j _ => hterm i j))
      refine ⟨u0, mem_univ _, sum_pos' (fun j _ => hterm u0 j) ⟨v0, mem_univ _, ?_⟩⟩
      rw [ite_eq_left hedge]
      have : 1 ≤ Zij G x u0 v0 := S_one_ge hx0 ⟨disjoint_empty_left _, disjoint_empty_left _⟩
      have : 0 < (vac G x u0 - vac G x v0) ^ 2 := by
        have := hE u0 v0 hedge
        have : vac G x u0 - vac G x v0 ≠ 0 := sub_ne_zero.2 this
        positivity
      have := hx u0; have := hx v0
      positivity
    have : ∑ i, x i * vac G x i ^ 2 < varf f G x := by
      apply lt_of_mul_lt_mul_left _ hZ.le
      linarith only [hvar_low, hD, hres]
    exact sub_pos.mpr (hsq.trans_lt this)

theorem row_eq (G : SimpleGraph V) (x : V → ℝ) (i : V) :
    row G x i = S G x (fun I => (I ∩ nb G i).card ≤ 1) (fun _ => 1) := by
  have hQ : ∀ j, S G x (fun I => I ∩ nb G i = {j}) (fun _ => 1) =
      if j = i then x i * Zv G x i else if G.Adj i j then x j * Zij G x i j else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, ← S_mem]
      apply S_congr (fun I hI => ?_) (fun _ _ _ => rfl)
      constructor
      · intro h
        have : j ∈ I ∩ nb G j := by rw [h]; exact mem_singleton_self j
        exact (mem_inter.1 this).1
      · intro h
        ext u
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hu, hnb⟩
          rcases mem_nb.1 hnb with h' | h'
          · exact h'
          · exact absurd h' (hI j h u hu)
        · rintro rfl; exact ⟨h, self_mem_nb G u⟩
    · rw [ite_eq_right hji]
      by_cases ha : G.Adj i j
      · rw [ite_eq_left ha]
        have hjnb : j ∈ nb G i := mem_nb.2 (Or.inr ha)
        have e : S G x (fun I => I ∩ nb G i = {j}) (fun _ => 1) =
            S G x (fun I => I ∩ nb G i = {j} ∧ j ∈ I) (fun _ => 1) := by
          apply S_congr (fun I _ => ?_) (fun _ _ _ => rfl)
          constructor
          · intro h
            refine ⟨h, ?_⟩
            have : j ∈ I ∩ nb G i := by rw [h]; exact mem_singleton_self j
            exact (mem_inter.1 this).1
          · exact fun h => h.1
        rw [e, S_insert]
        congr 1
        rw [Zij_comm]
        apply S_congr (fun J _ => ?_) (fun _ _ _ => rfl)
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [disjoint_left]
          intro u hu hunb
          have : u ∈ insert j J ∩ nb G i := mem_inter.2 ⟨mem_insert_of_mem hu, hunb⟩
          rw [h2, mem_singleton] at this
          subst this
          exact disjoint_left.1 h1 hu (self_mem_nb G u)
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          ext u
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hu | hu, hunb⟩
            · exact hu
            · exact absurd hunb (disjoint_left.1 h2 hu)
          · rintro rfl; exact ⟨Or.inl rfl, hjnb⟩
      · rw [ite_eq_right ha]
        apply S_false
        intro I _ h
        have : j ∈ I ∩ nb G i := by rw [h]; exact mem_singleton_self j
        rcases mem_nb.1 (mem_inter.1 this).2 with h' | h'
        · exact hji h'
        · exact ha h'
  have hs : S G x (fun I => (I ∩ nb G i).card ≤ 1) (fun _ => 1) =
      Zv G x i + ∑ j, S G x (fun I => I ∩ nb G i = {j}) (fun _ => 1) := by
    simp only [Zv, S_def]
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro I _
    by_cases h1 : Indep G I
    · rcases (I ∩ nb G i).eq_empty_or_nonempty with h0 | hne
      · have hd : Disjoint I (nb G i) := disjoint_iff_inter_eq_empty.2 h0
        have : ∀ j : V, (∅ : Finset V) ≠ {j} := fun j h => (singleton_nonempty j).ne_empty h.symm
        simp [h1, h0, hd, this]
      · have hd : ¬ Disjoint I (nb G i) := fun h => hne.ne_empty (disjoint_iff_inter_eq_empty.1 h)
        by_cases hc : (I ∩ nb G i).card ≤ 1
        · obtain ⟨k, hk⟩ := card_eq_one.1 (le_antisymm hc hne.card_pos)
          simp [h1, hd, hk]
        · have : ∀ j, I ∩ nb G i ≠ {j} := fun j h => hc (by rw [h, card_singleton])
          simp [h1, hd, hc, this]
    · simp [h1]
  rw [hs, sum_congr rfl (fun j _ => hQ j)]
  have hj : ∀ j, (if j = i then x i * Zv G x i else if G.Adj i j then x j * Zij G x i j else 0) =
      (if j = i then x i * Zv G x i else 0) + (if G.Adj i j then x j * Zij G x i j else 0) := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp_rw [hj, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  unfold row; ring

theorem sharp_lower {f : Finset V → ι → ℝ} {e : V → ι → ℝ} {g : V → ℝ} (G : SimpleGraph V)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (he : ∀ v, ∑ c, (e v c)^2 ≤ 1) (hg : ∀ v, 0 ≤ g v)
    (hf : IncBy f e g G) :
    ∑ i, g i ^ 2 * (x i * vac G x i ^ 2 / (row G x i / Z G x)) ≤ varf f G x := by
  have hZ := Z_pos (G := G) hx
  have hv : ∀ i, 0 < Zv G x i := fun i => lt_of_lt_of_le one_pos (one_le_Zv hx i)
  have hK : ∀ i, 0 < row G x i := by
    intro i
    have h1 : 0 ≤ ∑ j, (if G.Adj i j then x j * Zij G x i j else 0) := by
      refine sum_nonneg fun j _ => ?_
      have h2 : 0 ≤ Zij G x i j := S_nonneg hx (fun _ _ _ => zero_le_one)
      have := hx j
      split_ifs <;> positivity
    have := hv i; have := hx i
    unfold row; positivity
  have h' := test_lower G hx he hf (fun i => g i * Zv G x i / row G x i)
    (fun i => div_nonneg (mul_nonneg (hg i) (hv i).le) (hK i).le)
  have hr := sum_nonneg fun c (_ : c ∈ univ) =>
    res_nonneg f e G hx (fun i => g i * Zv G x i / row G x i) c
  have hn := energy_nonneg G hx (fun i => g i * Zv G x i / row G x i)
  have h : 2 * ∑ i, (g i * Zv G x i / row G x i) * (g i * (x i * Zv G x i)) -
      ∑ i, (g i * Zv G x i / row G x i) ^ 2 * (x i * row G x i) ≤ Z G x * varf f G x := by
    linarith only [h', hr, hn]
  apply le_of_mul_le_mul_left _ hZ
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h1 := (hK i).ne'
  have h2 := hZ.ne'
  rw [vac]
  field_simp
  ring

end Stat
end DaviesKangOccupancy
