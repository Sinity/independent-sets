import Statistics.Theorems

/-!
# Insertions of unequal size

If inserting `v` moves the statistic by at least `g v ≥ 0`, one may ask for
`∑ v, x v (g v)² / (1 + x(N[v]))² ≤ Var f`.

* `variance_insertion_lower_bound` is a bound of a different shape that holds on every graph.
* `variance_unequal_iff`: for arbitrary real statistics the inequality above holds at all
  activities and all sizes `g` exactly when the graph is a union of cliques.
* `claw_counterexample`: for linear statistics it already fails on every graph with a claw.
-/

open Finset
open scoped Classical
open DaviesKangOccupancy

noncomputable section
namespace HardCore
universe u
variable {V : Type u} [Fintype V] {ι : Type} [Fintype ι]
variable (G : SimpleGraph V) {x : V → ℝ}

/-- Inserting `v` moves `f` by at least `g v` in the direction `e v`. -/
def InsertionsAtLeast (G : SimpleGraph V) (f : Finset V → ι → ℝ) (e : V → ι → ℝ) (g : V → ℝ) :
    Prop :=
  ∀ v J, v ∉ J → G.IsIndepSet ((insert v J : Finset V) : Set V) →
    g v ≤ ∑ c, e v c * (f (insert v J) c - f J c)

theorem insertionsAtLeast_iff (f : Finset V → ι → ℝ) (e : V → ι → ℝ) (g : V → ℝ) :
    InsertionsAtLeast G f e g ↔ Stat.IncBy f e g G := by
  constructor <;> intro h v J hv hJ
  · exact h v J hv ((indep_iff_isIndepSet G _).1 hJ)
  · exact h v J hv ((indep_iff_isIndepSet G _).2 hJ)

/-- The probability that at most one vertex of the closed neighborhood of `v` is chosen. -/
def atMostOne (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ :=
  expect G x fun I => if (I.filter fun u => u = v ∨ G.Adj v u).card ≤ 1 then 1 else 0

theorem atMostOne_eq (v : V) : atMostOne G x v = Stat.row G x v / Z G x := by
  rw [atMostOne, expect_eq, Stat.row_eq]
  congr 1
  simp only [S_def]
  apply sum_congr rfl
  intro I _
  have : I.filter (fun u => u = v ∨ G.Adj v u) = I ∩ nb G v := by
    ext u; simp [mem_nb]
  rw [this]
  by_cases h1 : Indep G I <;> by_cases h2 : (I ∩ nb G v).card ≤ 1 <;> simp [h1, h2]

/-- **Every graph, every insertion size.** With `p v = Pr(v ∈ I)` and
`ρ v = Pr(|I ∩ N[v]| ≤ 1)`, the variance is at least `∑ v, (g v)² (p v)² / (x v ρ v)`.
Terms with `x v = 0` are zero. -/
theorem variance_insertion_lower_bound (hx : ∀ v, 0 ≤ x v) {f : Finset V → ι → ℝ}
    {e : V → ι → ℝ} {g : V → ℝ} (he : ∀ v, ∑ c, e v c ^ 2 ≤ 1) (hg : ∀ v, 0 ≤ g v)
    (hf : InsertionsAtLeast G f e g) :
    ∑ v, g v ^ 2 * marginal G x v ^ 2 / (x v * atMostOne G x v) ≤ varianceStat G x f := by
  rw [varianceStat_eq G hx]
  refine le_trans (le_of_eq ?_) (Stat.sharp_lower G hx he hg ((insertionsAtLeast_iff G f e g).1 hf))
  apply sum_congr rfl
  intro v _
  rw [atMostOne_eq, marginal_eq, vac]
  by_cases h : x v = 0
  · simp [h]
  · by_cases h2 : Stat.row G x v / Z G x = 0
    · simp [h2]
    · field_simp

/-- On a union of cliques the inequality holds for all insertion sizes. -/
theorem variance_unequal_of_cliques (hG : IsCliqueUnion G) (hx : ∀ v, 0 ≤ x v)
    {f : Finset V → ι → ℝ} {e : V → ι → ℝ} {g : V → ℝ} (he : ∀ v, ∑ c, e v c ^ 2 ≤ 1)
    (hg : ∀ v, 0 ≤ g v) (hf : InsertionsAtLeast G f e g) :
    ∑ v, x v * g v ^ 2 / (1 + closedSum G x v) ^ 2 ≤ varianceStat G x f := by
  have hC := (cliqueUnion_iff G).2 hG
  have hZ := (Z_pos (G := G) hx).ne'
  rw [varianceStat_eq G hx]
  refine le_trans (le_of_eq ?_) (Stat.sharp_lower G hx he hg ((insertionsAtLeast_iff G f e g).1 hf))
  apply sum_congr rfl
  intro v _
  rw [Stat.cluster_row hC, div_self hZ, div_one, Stat.cluster_vac hC hx, closedSum_eq, one_div_pow]
  ring

/-! ### Laws supported on few vertices -/

theorem S_supported (x : V → ℝ) (T : Finset V) (hoff : ∀ v, v ∉ T → x v = 0)
    (φ : Finset V → ℝ) :
    S G x (fun _ => True) φ = ∑ I ∈ T.powerset, if Indep G I then wt x I * φ I else 0 := by
  rw [S_def]
  simp only [and_true]
  symm
  apply sum_subset (subset_univ _)
  intro I _ hI
  rw [mem_powerset, not_subset] at hI
  obtain ⟨v, hv, hvT⟩ := hI
  rw [wt, prod_eq_zero hv (hoff v hvT)]
  simp

omit [Fintype V] in
theorem sum_powerset_one (a : V) (F : Finset V → ℝ) :
    ∑ I ∈ ({a} : Finset V).powerset, F I = F ∅ + F {a} := by
  rw [← insert_empty_eq a, sum_powerset_insert (notMem_empty a)]; simp

omit [Fintype V] in
theorem sum_powerset_two {a b : V} (h : a ≠ b) (F : Finset V → ℝ) :
    ∑ I ∈ ({a, b} : Finset V).powerset, F I = F ∅ + F {b} + (F {a} + F {a, b}) := by
  rw [sum_powerset_insert (by simp [h]), sum_powerset_one, sum_powerset_one]; simp

omit [Fintype V] in
theorem sum_powerset_three {a b c : V} (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c)
    (F : Finset V → ℝ) :
    ∑ I ∈ ({a, b, c} : Finset V).powerset, F I =
      F ∅ + F {c} + (F {b} + F {b, c}) + (F {a} + F {a, c} + (F {a, b} + F {a, b, c})) := by
  rw [sum_powerset_insert (by simp [h₁, h₂]), sum_powerset_two h₃, sum_powerset_two h₃]; simp

/-- Variance of a real statistic. -/
def variance (G : SimpleGraph V) (x : V → ℝ) (f : Finset V → ℝ) : ℝ :=
  expect G x fun I => (f I - expect G x f) ^ 2

theorem variance_eq_stat (x : V → ℝ) (f : Finset V → ℝ) :
    variance G x f = varianceStat (ι := Unit) G x (fun I _ => f I) := by
  simp [variance, varianceStat]

theorem variance_eq_moments (hx : ∀ v, 0 ≤ x v) (f : Finset V → ℝ) :
    variance G x f = S G x (fun _ => True) (fun I => f I ^ 2) / Z G x -
      (S G x (fun _ => True) f / Z G x) ^ 2 := by
  rw [variance_eq_stat, varianceStat_eq G hx]
  simp [varf, mf]

section path
variable {G} {i j k : V}

/-- Activities 10, 100, 10 on a path and zero elsewhere. -/
def pathActivity (i j k : V) (v : V) : ℝ := if v = j then 100 else if v = i ∨ v = k then 10 else 0

/-- The statistic of the counterexample. -/
def pathStatistic (i j k : V) (I : Finset V) : ℝ :=
  if j ∈ I then 1 else if i ∈ I ∨ k ∈ I then 100 / 101 else 0

theorem path_sum (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k) (hne : i ≠ k)
    (φ : Finset V → ℝ) :
    S G (pathActivity i j k) (fun _ => True) φ =
      φ ∅ + 10 * φ {i} + 100 * φ {j} + 10 * φ {k} + 100 * φ {i, k} := by
  have h1 := G.ne_of_adj hij
  have h2 := G.ne_of_adj hjk
  have a1 := hij.symm
  have a2 := hjk.symm
  have a3 : ¬ G.Adj k i := fun h => hik h.symm
  rw [S_supported G _ {i, j, k} (by
    intro v hv
    simp only [mem_insert, mem_singleton, not_or] at hv
    simp [pathActivity, hv.1, hv.2.1, hv.2.2])]
  rw [sum_powerset_three h1 hne h2]
  simp [Indep, wt, pathActivity, hij, hjk, hik, a1, a2, a3, h1, h2.symm, hne, hne.symm]
  ring

end path

/-- If some path `i - j - k` is induced, unequal insertion sizes break the inequality. -/
theorem path_counterexample (hG : ¬ IsCliqueUnion G) :
    ∃ (x : V → ℝ) (f : Finset V → ℝ) (g : V → ℝ), (∀ v, 0 ≤ x v) ∧ (∀ v, 0 ≤ g v) ∧
      (∀ v J, v ∉ J → G.IsIndepSet ((insert v J : Finset V) : Set V) →
        g v ≤ f (insert v J) - f J) ∧
      variance G x f < ∑ v, x v * g v ^ 2 / (1 + closedSum G x v) ^ 2 := by
  rw [← cliqueUnion_iff] at hG
  unfold Cluster at hG
  push Not at hG
  obtain ⟨i, j, k, hij, hjk, hne, hik⟩ := hG
  have h1 := G.ne_of_adj hij
  have h2 := G.ne_of_adj hjk
  have hx : ∀ v, 0 ≤ pathActivity i j k v := by
    intro v; unfold pathActivity; split_ifs <;> norm_num
  refine ⟨pathActivity i j k, pathStatistic i j k, fun v => if v = j then 1 else 0, hx,
    fun v => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · intro v J hv hJ
    rw [← indep_iff_isIndepSet] at hJ
    by_cases hvj : v = j
    · subst hvj
      have hi : i ∉ J := fun h => hJ i (mem_insert_of_mem h) v (mem_insert_self _ _) hij
      have hk : k ∉ J := fun h => hJ v (mem_insert_self _ _) k (mem_insert_of_mem h) hjk
      simp [pathStatistic, hv, hi, hk]
    · have hj' : j ∈ insert v J ↔ j ∈ J := by simp [Ne.symm hvj]
      simp only [hvj, ite_false, pathStatistic, hj', sub_nonneg]
      by_cases hj : j ∈ J
      · simp [hj]
      · simp only [hj, ite_false]
        by_cases h : i ∈ J ∨ k ∈ J
        · have h' : i ∈ insert v J ∨ k ∈ insert v J :=
            h.imp (fun h => mem_insert_of_mem h) (fun h => mem_insert_of_mem h)
          rw [ite_eq_left h, ite_eq_left h']
        · rw [ite_eq_right h]; split_ifs <;> norm_num
  · have hZ : Z G (pathActivity i j k) = 221 := by
      rw [Z, path_sum hij hjk hik hne]; norm_num
    have hvar : variance G (pathActivity i j k) (pathStatistic i j k) = 100 / 101 / 221 := by
      rw [variance_eq_moments G hx, hZ, path_sum hij hjk hik hne, path_sum hij hjk hik hne]
      simp [pathStatistic, h1.symm, h2]
      norm_num
    have hsum : closedSum G (pathActivity i j k) j = 120 := by
      rw [closedSum_eq, sN]
      have : ∑ u ∈ nb G j, pathActivity i j k u = ∑ u ∈ ({i, j, k} : Finset V),
          pathActivity i j k u := by
        symm
        apply sum_subset
        · intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact mem_nb.2 (Or.inr hij.symm)
          · exact self_mem_nb G u
          · exact mem_nb.2 (Or.inr hjk)
        · intro u _ hu
          simp only [mem_insert, mem_singleton, not_or] at hu
          simp [pathActivity, hu.1, hu.2.1, hu.2.2]
      rw [this, sum_insert (by simp [h1, hne]), sum_pair h2]
      simp [pathActivity, h1, h2.symm]; norm_num
    rw [hvar]
    simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_ite,
      mul_one, mul_zero, ite_div, zero_div, sum_ite_eq', mem_univ, ite_true]
    rw [hsum]
    simp [pathActivity]; norm_num

/-- For arbitrary real statistics, unequal insertion sizes are allowed at all activities exactly on
unions of cliques. -/
theorem variance_unequal_iff :
    (∀ (x : V → ℝ) (f : Finset V → ℝ) (g : V → ℝ), (∀ v, 0 ≤ x v) → (∀ v, 0 ≤ g v) →
      (∀ v J, v ∉ J → G.IsIndepSet ((insert v J : Finset V) : Set V) →
        g v ≤ f (insert v J) - f J) →
      ∑ v, x v * g v ^ 2 / (1 + closedSum G x v) ^ 2 ≤ variance G x f) ↔ IsCliqueUnion G := by
  constructor
  · intro h
    by_contra hG
    obtain ⟨x, f, g, hx, hg, hf, hlt⟩ := path_counterexample G hG
    exact absurd hlt (not_lt.2 (h x f g hx hg hf))
  · intro hG x f g hx hg hf
    rw [variance_eq_stat]
    exact variance_unequal_of_cliques G hG hx (e := fun _ _ => 1) (by simp) hg
      (fun v J hv hJ => by simpa using hf v J hv hJ)

/-! ### Claws and linear statistics -/

/-- No vertex has three pairwise nonadjacent neighbors. -/
def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ c a b d, G.Adj c a → G.Adj c b → G.Adj c d → a ≠ b → a ≠ d → b ≠ d →
    G.Adj a b ∨ G.Adj a d ∨ G.Adj b d

/-- On every graph with a claw the scores of single vertices already break the inequality with
weights `(w v)²`. -/
theorem claw_counterexample (hG : ¬ ClawFree G) :
    ∃ (x w : V → ℝ), (∀ v, 0 ≤ x v) ∧ (∀ v, 0 ≤ w v) ∧
      varianceScore G x w < ∑ v, x v * w v ^ 2 / (1 + closedSum G x v) ^ 2 := by
  unfold ClawFree at hG
  push Not at hG
  obtain ⟨c, a, b, d, ha, hb, hd, hab, had, hbd, nab, nad, nbd⟩ := hG
  have ca := G.ne_of_adj ha
  have cb := G.ne_of_adj hb
  have cd := G.ne_of_adj hd
  have nba : ¬ G.Adj b a := fun h => nab h.symm
  have nda : ¬ G.Adj d a := fun h => nad h.symm
  have ndb : ¬ G.Adj d b := fun h => nbd h.symm
  let x : V → ℝ := fun v => if v = c then 1 else if v = a ∨ v = b ∨ v = d then 8 else 0
  have hxc : x c = 1 := by simp [x]
  have hxa : x a = 8 := by simp [x, ca.symm]
  have hxb : x b = 8 := by simp [x, cb.symm]
  have hxd : x d = 8 := by simp [x, cd.symm]
  have hx : ∀ v, 0 ≤ x v := by intro v; simp only [x]; split_ifs <;> norm_num
  have hoff : ∀ v, v ∉ ({c, a, b, d} : Finset V) → x v = 0 := by
    intro v hv
    simp only [mem_insert, mem_singleton, not_or] at hv
    simp [x, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
  have hS : ∀ s t : ℝ, S G x (fun _ => True) (fun I => if c ∈ I then s else t) = s + 729 * t := by
    intro s t
    rw [S_supported G _ {c, a, b, d} hoff, sum_powerset_insert (by simp [ca, cb, cd]),
      sum_powerset_three hab had hbd, sum_powerset_three hab had hbd]
    simp [Indep, wt, ha, hb, hd, ha.symm, hb.symm, hd.symm, nab, nad, nbd, nba, nda, ndb,
      ca, cb, cd, hab, had, hbd,
      hxc, hxa, hxb, hxd]
    ring
  let w : V → ℝ := fun v => if v = c then 1 else 0
  have hw : ∀ I : Finset V, score w I = if c ∈ I then 1 else 0 := by intro I; simp [score, w]
  refine ⟨x, w, hx, fun v => by simp only [w]; split_ifs <;> norm_num, ?_⟩
  have hZ : Z G x = 730 := by
    have := hS 1 1
    simp only [ite_self] at this
    rw [Z, this]; norm_num
  have hvar : varianceScore G x w = 729 / 730 ^ 2 := by
    change variance G x (score w) = _
    have hs : score w = fun I => if c ∈ I then (1 : ℝ) else 0 := funext hw
    rw [variance_eq_moments G hx, hZ, hs]
    have h2 : (fun I : Finset V => (if c ∈ I then (1 : ℝ) else 0) ^ 2) =
        fun I => if c ∈ I then (1 : ℝ) else 0 := by funext I; split_ifs <;> norm_num
    rw [h2, hS]; norm_num
  have hsum : closedSum G x c = 25 := by
    rw [closedSum_eq, sN]
    have : ∑ u ∈ nb G c, x u = ∑ u ∈ ({c, a, b, d} : Finset V), x u := by
      symm
      apply sum_subset
      · intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact self_mem_nb G u
        · exact mem_nb.2 (Or.inr ha)
        · exact mem_nb.2 (Or.inr hb)
        · exact mem_nb.2 (Or.inr hd)
      · intro u _ hu; exact hoff u hu
    rw [this, sum_insert (by simp [ca, cb, cd]), sum_insert (by simp [hab, had]), sum_pair hbd,
      hxc, hxa, hxb, hxd]
    norm_num
  rw [hvar]
  simp only [w, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_ite,
    mul_one, mul_zero, ite_div, zero_div, sum_ite_eq', mem_univ, ite_true]
  rw [hsum, hxc]
  norm_num

end HardCore
