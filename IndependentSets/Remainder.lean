import IndependentSets.Variance

/- Adapted from Cinna Davis and OpenAI Codex, DaviesKangOccupancy/Variance.lean
(row_le and var_lower, 7321bdbfad2d8114b73205d94ea99c337c31c0aa)
and the bipartition argument in Proof/Strictness.lean.
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy.VQuant
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) {x : V → ℝ}

def deficit (x : V → ℝ) (i : V) :=
  Z G x - ((1 + x i) * Zv G x i + ∑ j, (if G.Adj i j then x j * Zij G x i j else 0))

def energy (x : V → ℝ) (i j : V) :=
  if G.Adj i j then x i * x j * Zij G x i j * (vac G x i - vac G x j)^2 else 0

/-- Keep both the edge energy and the missing row mass in the score estimate. -/
theorem score (hx : ∀ i, 0 ≤ x i) :
    (1 / 2) * (∑ i, ∑ j, energy G x i j) +
      (∑ i, vac G x i ^ 2 * (x i * deficit G x i)) ≤
    Z G x * (var G x - ∑ i, x i * vac G x i ^ 2) := by
  unfold energy deficit
  have hZ := Z_pos (G := G) hx
  set a := vac G x with ha
  set m := Y G x / Z G x with hm
  -- nonnegativity of the square
  have h0 : 0 ≤ S G x (fun _ => True)
      (fun I => ((I.card : ℝ) - m - ∑ i, a i * Yi G x i I) ^ 2) :=
    S_nonneg hx (fun I _ _ => sq_nonneg _)
  have eq1 : S G x (fun _ => True)
      (fun I => ((I.card : ℝ) - m - ∑ i, a i * Yi G x i I) ^ 2) =
      S G x (fun _ => True) (fun I => (I.card : ℝ) ^ 2) - 2 * m * Y G x + m ^ 2 * Z G x
        - 2 * ∑ i, a i * (x i * Zv G x i - m * 0) + ∑ i, ∑ j, a i * a j * Cm G x i j := by
    have pt : ∀ I : Finset V, ((I.card : ℝ) - m - ∑ i, a i * Yi G x i I) ^ 2 =
        (I.card : ℝ) ^ 2 + (-(2 * m)) * (I.card : ℝ) + m ^ 2 * 1
          + ∑ i, (-(2 * a i)) * ((I.card : ℝ) * Yi G x i I - m * Yi G x i I)
          + ∑ i, ∑ j, (a i * a j) * (Yi G x i I * Yi G x j I) := by
      intro I
      have : (∑ i, a i * Yi G x i I) ^ 2 = ∑ i, ∑ j, (a i * a j) * (Yi G x i I * Yi G x j I) := by
        rw [sq, sum_mul_sum]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
      have h2 : ∑ i, (-(2 * a i)) * ((I.card : ℝ) * Yi G x i I - m * Yi G x i I) =
          -2 * ((I.card : ℝ) - m) * ∑ i, a i * Yi G x i I := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      rw [this.symm.trans rfl] at *
      rw [h2, ← this]
      ring
    rw [S_congr (fun _ _ => Iff.rfl) (fun I _ _ => pt I)]
    rw [S_add, S_add, S_add, S_add, S_const_mul, S_const_mul, S_sum, S_sum]
    simp_rw [S_sum, S_const_mul, S_sub, S_const_mul, S_card_Yi, S_Yi, S_Yi_Yi]
    rw [← Y, ← Z]
    have h4 : ∑ i, -(2 * a i) * (x i * Zv G x i - m * 0) =
        -(2 * ∑ i, a i * (x i * Zv G x i - m * 0)) := by
      rw [mul_sum, ← sum_neg_distrib]; apply sum_congr rfl; intro i _; ring
    rw [h4]; ring
  have hvar : S G x (fun _ => True) (fun I => (I.card : ℝ) ^ 2) - 2 * m * Y G x + m ^ 2 * Z G x
      = Z G x * var G x := by
    have hZ' := hZ.ne'
    rw [var, ← Y2, hm]; field_simp; ring
  -- the quadratic form
  have hquad : ∑ i, ∑ j, a i * a j * Cm G x i j =
      ∑ i, a i ^ 2 * (x i * ((1 + x i) * Zv G x i +
        ∑ j, (if G.Adj i j then x j * Zij G x i j else 0))) -
      (1 / 2) * ∑ i, ∑ j, (if G.Adj i j then
        x i * x j * Zij G x i j * (a i - a j) ^ 2 else 0) := by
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
  -- combine
  have hlin : ∑ i, a i * (x i * Zv G x i - m * 0) = Z G x * ∑ i, x i * a i ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ha, vac]; field_simp; ring
  have hrow2 : ∑ i, a i ^ 2 * (x i * Z G x) = Z G x * ∑ i, x i * a i ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [eq1, hvar, hquad, hlin] at h0
  simp only [mul_sub, sum_sub_distrib]
  rw [hrow2]
  linarith only [h0]

theorem wedge_mass (hx : ∀ v, 0 ≤ x v) {a i b : V} (hai : G.Adj a i)
    (hib : G.Adj i b) (hne : a ≠ b) (hab : ¬ G.Adj a b) :
    x a * x b * Zij G x a b ≤ deficit G x i := by
  unfold deficit
  have pair := S_mem_mem G x a b
  rw [ite_eq_right hne, ite_eq_right hab] at pair
  rw [← pair, le_sub_iff_add_le]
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
  have hsum : (1 + x i) * Zv G x i + ∑ j, (if G.Adj i j then x j * Zij G x i j else 0) =
      Zv G x i + ∑ j, S G x (fun I => I ∩ nb G i = {j}) (fun _ => 1) := by
    rw [sum_congr rfl (fun j _ => hQ j)]
    have : ∀ j, (if j = i then x i * Zv G x i else if G.Adj i j then x j * Zij G x i j else 0) =
        (if j = i then x i * Zv G x i else 0) + (if G.Adj i j then x j * Zij G x i j else 0) := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [sum_congr rfl (fun j _ => this j), sum_add_distrib, sum_ite_eq']
    simp; ring
  rw [hsum, Z, Zv]
  simp only [S_def]
  rw [sum_comm (s := (univ : Finset V)), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro I _
  by_cases hI : Indep G I
  · have hw := wt_nonneg hx I
    simp only [hI, true_and, and_true, ite_true, mul_one]
    by_cases hp : a ∈ I ∧ b ∈ I
    · have ha : a ∈ I ∩ nb G i := mem_inter.mpr ⟨hp.1, mem_nb.mpr (.inr hai.symm)⟩
      have hb : b ∈ I ∩ nb G i := mem_inter.mpr ⟨hp.2, mem_nb.mpr (.inr hib)⟩
      have hnd : ¬ Disjoint I (nb G i) := fun h =>
        disjoint_left.mp h hp.1 (mem_inter.mp ha).2
      have hn (j : V) : I ∩ nb G i ≠ {j} := by
        intro e
        rw [e, mem_singleton] at ha hb
        exact hne (ha.trans hb.symm)
      simp [hp, hnd, hn]
    rw [ite_eq_right hp, zero_add]
    by_cases hex : ∃ j₀, I ∩ nb G i = {j₀}
    · obtain ⟨j₀, hj₀⟩ := hex
      have : ∀ j, (I ∩ nb G i = {j}) ↔ j₀ = j := by
        intro j; rw [hj₀, singleton_inj]
      simp only [this, sum_ite_eq, mem_univ, ite_true]
      have hnd : ¬ Disjoint I (nb G i) := by
        rw [disjoint_iff_inter_eq_empty, hj₀]; exact (singleton_nonempty j₀).ne_empty
      simp [hnd]
    · push Not at hex
      simp only [hex, ite_false, sum_const_zero, add_zero]
      split_ifs <;> linarith
  · simp [hI]


def Ordered (x : V → ℝ) : Prop :=
  (∀ i j, G.Adj i j → vac G x i ≠ vac G x j) ∧
  (∀ i j k, G.Adj i j → G.Adj j k → i ≠ k → vac G x i < vac G x j →
    vac G x j < vac G x k → False)

theorem compare (hx : ∀ v, 0 < x v) (ho : Ordered G x) :
    vb G x ≤ ∑ v, x v * vac G x v ^ 2 := by
  obtain ⟨hE,hB⟩ := ho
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
  refine le_of_eq_of_le ?_ (squares_comparison G hx U hU hord)
  unfold vb
  apply sum_congr rfl
  intro v _
  rw [one_div_pow, ← div_eq_mul_one_div]

def cost (x : V → ℝ) (A : Finset V) := ∏ v ∈ A, (1 + x v)

omit [Fintype V] in
theorem cost_pos (hx : ∀ i, 0 ≤ x i) (A : Finset V) : 0 < cost x A :=
  prod_pos fun i _ => add_pos_of_pos_of_nonneg zero_lt_one (hx i)

/-- Removing one vertex costs at most its free partition factor. -/
theorem avoid (hx : ∀ i, 0 ≤ x i) (A : Finset V) :
    Z G x ≤ cost x A * S G x (fun I => Disjoint I A) (fun _ => 1) := by
  induction A using Finset.induction_on with
  | empty => simp [cost, Z]
  | @insert v A hv ih =>
    let P := fun I : Finset V => Disjoint I A
    let B := S G x (fun I => Disjoint I (insert v A)) (fun _ => 1)
    have h : S G x P (fun _ => 1) ≤ (1 + x v) * B := by
      rw [S_split G x P _ (fun I => v ∈ I), S_insert, add_mul, one_mul]
      apply add_le_add
      · apply S_le_of_imp hx _ (fun _ _ _ => zero_le_one)
        intro I _ hI
        exact disjoint_insert_right.mpr ⟨hI.2, hI.1⟩
      · apply mul_le_mul_of_nonneg_left _ (hx v)
        apply S_le_of_imp hx _ (fun _ _ _ => zero_le_one)
        intro I _ hI
        exact disjoint_insert_right.mpr
          ⟨fun h => disjoint_left.mp hI.1 h (self_mem_nb G v),
            disjoint_left.mpr fun _ hu => disjoint_left.mp hI.2 (mem_insert_of_mem hu)⟩
    refine ih.trans ((mul_le_mul_of_nonneg_left h (cost_pos hx A).le).trans_eq ?_)
    unfold cost B
    rw [prod_insert hv]
    ring

theorem pair_floor (hx : ∀ i, 0 ≤ x i) (a b : V) :
    Z G x / cost x (nb G a ∪ nb G b) ≤ Zij G x a b := by
  apply (div_le_iff₀ (cost_pos hx _)).mpr
  rw [mul_comm]
  simpa only [disjoint_union_right, Zij] using avoid G hx (nb G a ∪ nb G b)

theorem vacancy_floor (hx : ∀ i, 0 ≤ x i) (i : V) :
    1 / cost x (nb G i) ≤ vac G x i := by
  rw [vac, div_le_div_iff₀ (cost_pos hx _) (Z_pos hx), one_mul, mul_comm]
  exact avoid G hx _

theorem energy_nonneg (hx : ∀ i, 0 ≤ x i) (i j : V) : 0 ≤ energy G x i j := by
  unfold energy
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hx i) (hx j))
      (Zij_nonneg G hx i j)) (sq_nonneg _)
  · exact le_rfl

theorem deficit_nonneg (hx : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ deficit G x i :=
  sub_nonneg.mpr (row_le G hx i)

def row (x : V → ℝ) (i : V) := vac G x i ^ 2 * (x i * deficit G x i)

theorem row_nonneg (hx : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ row G x i :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (hx i) (deficit_nonneg G hx i))

/-- The factor 1/2 cancels against the two orientations. -/
theorem edge_le (hx : ∀ i, 0 ≤ x i) {a b : V} (hab : G.Adj a b) :
    energy G x a b ≤ (1 / 2) * (∑ i, ∑ j, energy G x i j) := by
  let f := fun i => ∑ j, energy G x i j
  have h : f a + f b ≤ ∑ i, f i := by
    calc
      _ = ∑ i ∈ ({a,b} : Finset V), f i := by simp [G.ne_of_adj hab]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => sum_nonneg fun j _ => energy_nonneg G hx i j)
  have he (i j : V) : energy G x i j ≤ f i :=
    single_le_sum (f := energy G x i) (fun k _ => energy_nonneg G hx i k) (mem_univ j)
  have e : energy G x b a = energy G x a b := by
    rw [energy, energy, ite_eq_left hab, ite_eq_left hab.symm, Zij_comm G x b a]
    ring
  change _ ≤ (1 / 2) * ∑ i, f i
  linarith only [he a b, he b a, h, e]

theorem ordered_score (hx : ∀ i, 0 < x i) (ho : Ordered G x) :
    (1 / 2) * (∑ i, ∑ j, energy G x i j) + (∑ i, row G x i) ≤
      Z G x * vg G x :=
  (score G (fun i => (hx i).le)).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (compare G hx ho) _) (Z_pos (fun i => (hx i).le)).le)

theorem ordered_edge (hx : ∀ i, 0 < x i) (ho : Ordered G x) {a b : V}
    (hab : G.Adj a b) :
    0 < energy G x a b / Z G x ∧ energy G x a b / Z G x ≤ vg G x := by
  have h := fun i => (hx i).le
  have hz := Z_pos (G := G) h
  constructor
  · apply div_pos _ hz
    rw [energy, ite_eq_left hab]
    have hZij : 1 ≤ Zij G x a b := S_one_ge h ⟨disjoint_empty_left _, disjoint_empty_left _⟩
    exact mul_pos (mul_pos (mul_pos (hx a) (hx b)) (zero_lt_one.trans_le hZij))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (ho.1 a b hab)))
  · rw [div_le_iff₀ hz, mul_comm]
    exact (edge_le G h hab).trans ((le_add_of_nonneg_right
      (sum_nonneg fun i _ => row_nonneg G h i)).trans (ordered_score G hx ho))

/-- A local witness with no partition functions or vacancy differences. -/
def bonus (x : V → ℝ) (a i b : V) :=
  x a * x i * x b / (cost x (nb G i)^2 * cost x (nb G a ∪ nb G b))

theorem bonus_pos (hx : ∀ i, 0 < x i) (a i b : V) : 0 < bonus G x a i b := by
  have h := fun j => (hx j).le
  exact div_pos (mul_pos (mul_pos (hx a) (hx i)) (hx b))
    (mul_pos (pow_pos (cost_pos h _) _) (cost_pos h _))

theorem bonus_le_row (hx : ∀ i, 0 ≤ x i) {a i b : V}
    (hai : G.Adj a i) (hib : G.Adj i b) (hne : a ≠ b) (hab : ¬ G.Adj a b) :
    Z G x * bonus G x a i b ≤ row G x i := by
  have h₁ := (mul_le_mul_of_nonneg_left (pair_floor G hx a b)
    (mul_nonneg (hx a) (hx b))).trans (wedge_mass G hx hai hib hne hab)
  have h₂ := pow_le_pow_left₀ (one_div_nonneg.mpr (cost_pos hx _).le) (vacancy_floor G hx i) 2
  calc
    _ = (1 / cost x (nb G i))^2 *
        (x i * (x a * x b * (Z G x / cost x (nb G a ∪ nb G b)))) := by
          unfold bonus
          simp only [div_eq_mul_inv, mul_inv]
          ring
    _ ≤ _ := mul_le_mul h₂ (mul_le_mul_of_nonneg_left h₁ (hx i))
      (mul_nonneg (hx i) (mul_nonneg (mul_nonneg (hx a) (hx b))
        (div_nonneg (Z_pos hx).le (cost_pos hx _).le))) (sq_nonneg _)

/-- Select at most one wedge per center. The selected paths may overlap freely. -/
theorem centers (hx : ∀ i, 0 ≤ x i) (C : Finset V) (a b : V → V)
    (hc : ∀ i ∈ C, G.Adj (a i) i ∧ G.Adj i (b i) ∧ a i ≠ b i ∧ ¬ G.Adj (a i) (b i)) :
    (1 / 2) * (∑ i, ∑ j, energy G x i j) / Z G x +
      (∑ i ∈ C, bonus G x (a i) i (b i)) ≤
      var G x - ∑ i, x i * vac G x i ^ 2 := by
  have hz := Z_pos (G := G) hx
  apply le_of_mul_le_mul_left _ hz
  rw [mul_add, mul_div_cancel₀ _ hz.ne', mul_sum C]
  refine le_trans (add_le_add le_rfl ?_) (score G hx)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := row G x)
    (subset_univ C) (fun i _ _ => row_nonneg G hx i))
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hr,hn,he⟩ := hc i hi
  exact bonus_le_row G hx hl hr hn he

theorem ordered_wedge (hx : ∀ i, 0 < x i) (ho : Ordered G x) {a i b : V}
    (hai : G.Adj a i) (hib : G.Adj i b) (hne : a ≠ b) (hab : ¬ G.Adj a b) :
    0 < bonus G x a i b ∧ bonus G x a i b ≤ vg G x := by
  have h := fun i => (hx i).le
  refine ⟨bonus_pos G hx a i b, le_of_mul_le_mul_left ?_ (Z_pos (G := G) h)⟩
  have hr : row G x i ≤ ∑ j, row G x j :=
    single_le_sum (f := row G x) (fun j _ => row_nonneg G h j) (mem_univ i)
  have he : 0 ≤ (1 / 2 : ℝ) * (∑ i, ∑ j, energy G x i j) :=
    mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => energy_nonneg G h i j)
  exact (bonus_le_row G h hai hib hne hab).trans
    (hr.trans ((le_add_of_nonneg_left he).trans (ordered_score G hx ho)))

theorem common_degree [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam)
    (ho : Ordered G (fun _ => lam)) {a i b : V}
    (hai : G.Adj a i) (hib : G.Adj i b) (hne : a ≠ b) (hab : ¬ G.Adj a b) :
    let r := lam^3 / (1 + lam)^(G.degree a + 2 * G.degree i + G.degree b + 3)
    0 < r ∧ r ≤ vg G (fun _ => lam) := by
  have hn (v : V) : (nb G v).card = G.degree v + 1 := by
    have e : nb G v = insert v (G.neighborFinset v) := by
      ext w; simp [mem_nb, SimpleGraph.mem_neighborFinset]
    rw [e, card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
  have hi : 0 < (nb G a ∩ nb G b).card := card_pos.mpr
    ⟨i, mem_inter.mpr ⟨mem_nb.mpr (.inr hai), mem_nb.mpr (.inr hib.symm)⟩⟩
  have hu := card_union_add_card_inter (nb G a) (nb G b)
  rw [hn, hn] at hu
  dsimp only
  refine ⟨by positivity, le_trans ?_ (ordered_wedge G (fun _ => hlam) ho hai hib hne hab).2⟩
  simp only [bonus, cost, prod_const, ← pow_mul, ← pow_add, hn]
  rw [show lam * lam * lam = lam ^ 3 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + lam) (by omega))

/-- The lower-vacancy endpoint must have another neighbor missing the higher one. -/
theorem extend_edge (hx : ∀ i, 0 ≤ x i) {a i : V}
    (hai : G.Adj a i) (hlt : vac G x i < vac G x a) :
    ∃ b, G.Adj i b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  by_contra! h
  have hs : nb G i ⊆ nb G a := by
    intro b hb
    rcases mem_nb.mp hb with rfl | hib
    · exact mem_nb.mpr (.inr hai)
    by_cases he : a = b
    · exact mem_nb.mpr (.inl he.symm)
    exact mem_nb.mpr (.inr (h b hib he))
  apply hlt.not_ge
  apply div_le_div_of_nonneg_right _ (Z_pos (G := G) hx).le
  exact S_le_of_imp hx (fun _ _ hI => Disjoint.mono_right hs hI) (fun _ _ _ => zero_le_one)

/-- Vertices with two nonadjacent neighbors. -/
def witnesses : Finset V :=
  univ.filter fun i => ∃ a b, G.Adj a i ∧ G.Adj i b ∧ a ≠ b ∧ ¬ G.Adj a b

theorem mem_witnesses {i : V} : i ∈ witnesses G ↔
    ∃ a b, G.Adj a i ∧ G.Adj i b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  simp [witnesses]

variable [DecidableRel G.Adj] {m M : ℝ} {D : ℕ}

private theorem uniform_bonus (hm : 0 < m) (lo : ∀ v, m ≤ x v) (hi : ∀ v, x v ≤ M)
    (hd : ∀ v, G.degree v ≤ D) {a i b : V} (hai : G.Adj a i) (hib : G.Adj i b) :
    m^3 / (1 + M)^(4 * D + 3) ≤ bonus G x a i b := by
  have hx := fun v => (hm.trans_le (lo v)).le
  have hM := (hm.trans_le (lo i)).trans_le (hi i)
  have hc (A : Finset V) : cost x A ≤ (1 + M)^A.card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun v _ => add_nonneg zero_le_one (hx v))
      (fun v _ => add_le_add_right (hi v) 1)
  have hn (v : V) : (nb G v).card ≤ D + 1 := by
    have e : nb G v = insert v (G.neighborFinset v) := by
      ext w; simp [mem_nb, SimpleGraph.mem_neighborFinset]
    rw [e, card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (hd v) _
  have ht : 0 < (nb G a ∩ nb G b).card := card_pos.mpr
    ⟨i, mem_inter.mpr ⟨mem_nb.mpr (.inr hai), mem_nb.mpr (.inr hib.symm)⟩⟩
  have hu := card_union_add_card_inter (nb G a) (nb G b)
  have hden : cost x (nb G i)^2 * cost x (nb G a ∪ nb G b) ≤ (1 + M)^(4 * D + 3) := by
    refine (mul_le_mul (pow_le_pow_left₀ (cost_pos hx _).le (hc (nb G i)) 2)
      (hc (nb G a ∪ nb G b)) (cost_pos hx _).le (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by linarith : 1 ≤ 1 + M)
    have := hn a
    have := hn i
    have := hn b
    omega
  have hnum : m^3 ≤ x a * x i * x b := by
    rw [show m^3 = m * m * m by ring]
    exact mul_le_mul (mul_le_mul (lo a) (lo i) hm.le (hx a)) (lo b) hm.le
      (mul_nonneg (hx a) (hx i))
  exact div_le_div₀ (mul_nonneg (mul_nonneg (hx a) (hx i)) (hx b)) hnum
    (mul_pos (pow_pos (cost_pos hx _) _) (cost_pos hx _)) hden

/-- On every graph the score includes one uniform payment per distinct center. -/
theorem counted_score (hm : 0 < m) (lo : ∀ v, m ≤ x v) (hi : ∀ v, x v ≤ M)
    (hd : ∀ v, G.degree v ≤ D) :
    (1 / 2) * (∑ i, ∑ j, energy G x i j) / Z G x +
      (witnesses G).card * (m^3 / (1 + M)^(4 * D + 3)) ≤
      var G x - ∑ i, x i * vac G x i ^ 2 := by
  have hx := fun v => (hm.trans_le (lo v)).le
  have hz := Z_pos (G := G) hx
  let r := m^3 / (1 + M)^(4 * D + 3)
  have h : ∑ _i ∈ witnesses G, Z G x * r ≤ ∑ i, row G x i := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := row G x)
      (subset_univ (witnesses G)) (fun i _ _ => row_nonneg G hx i))
    apply sum_le_sum
    intro i hi'
    obtain ⟨a,b,hai,hib,hne,hab⟩ := (mem_witnesses G).mp hi'
    exact (mul_le_mul_of_nonneg_left (uniform_bonus G hm lo hi hd hai hib) hz.le).trans
      (bonus_le_row G hx hai hib hne hab)
  rw [sum_const, nsmul_eq_mul, mul_left_comm] at h
  apply le_of_mul_le_mul_left _ hz
  rw [mul_add, mul_div_cancel₀ _ hz.ne']
  exact (add_le_add le_rfl h).trans (score G hx)

theorem counted_gap (hm : 0 < m) (lo : ∀ v, m ≤ x v) (hi : ∀ v, x v ≤ M)
    (hd : ∀ v, G.degree v ≤ D) (ho : Ordered G x) :
    (1 / 2) * (∑ i, ∑ j, energy G x i j) / Z G x +
      (witnesses G).card * (m^3 / (1 + M)^(4 * D + 3)) ≤ vg G x :=
  (counted_score G hm lo hi hd).trans
    (sub_le_sub_left (compare G (fun v => hm.trans_le (lo v)) ho) _)

/-- A single edge suffices for a bound uniform in graph size. -/
theorem weighted_edge (hm : 0 < m) (lo : ∀ v, m ≤ x v) (hi : ∀ v, x v ≤ M)
    (hd : ∀ v, G.degree v ≤ D) (ho : Ordered G x) {a i : V} (hai : G.Adj a i) :
    let r := m^3 / (1 + M)^(4 * D + 3)
    0 < r ∧ energy G x a i / Z G x + r ≤ vg G x := by
  have hx := fun v => (hm.trans_le (lo v)).le
  have hM := (hm.trans_le (lo i)).trans_le (hi i)
  have aux {v w : V} (he : G.Adj v w) (hlt : vac G x w < vac G x v) :
      (witnesses G).Nonempty := by
    obtain ⟨b,hb,hn,he'⟩ := extend_edge G hx he hlt
    exact ⟨w, (mem_witnesses G).mpr ⟨v, b, he, hb, hn, he'⟩⟩
  have hc : 1 ≤ (witnesses G).card := by
    apply card_pos.mpr
    rcases lt_or_gt_of_ne (ho.1 a i hai) with h | h
    · exact aux hai.symm h
    · exact aux hai h
  dsimp only
  refine ⟨by positivity, le_trans ?_ (counted_gap G hm lo hi hd ho)⟩
  exact add_le_add (div_le_div_of_nonneg_right (edge_le G hx hai) (Z_pos hx).le)
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hc))

theorem common_edge {lam : ℝ} (hlam : 0 < lam)
    (ho : Ordered G (fun _ => lam)) {a i : V} (hai : G.Adj a i)
    (hd : ∀ v, G.degree v ≤ D) :
    let r := lam^3 / (1 + lam)^(4 * D + 3)
    0 < r ∧ r < vg G (fun _ => lam) := by
  obtain ⟨hp, h⟩ := weighted_edge G hlam (fun _ => le_rfl) (fun _ => le_rfl) hd ho hai
  exact ⟨hp, lt_of_lt_of_le (lt_add_of_pos_left _ (ordered_edge G (fun _ => hlam) ho hai).1) h⟩

end DaviesKangOccupancy.VQuant
