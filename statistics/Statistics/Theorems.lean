import Statistics.Induction
import Statistics.Equality
import IndependentSets.HardCoreVariance

/-!
# Variance of a general statistic: the main theorem

`I` is a random independent set of the finite simple graph `G`, with probability proportional to
`∏ i ∈ I, x i` for activities `x v ≥ 0`. A statistic assigns a vector `f I : ι → ℝ` to each set.
It has *unit insertions* if adding a vertex `v` to a set moves it by at least one in a direction
`e v` that depends on `v` alone. Only sets of positive probability are tested.

* `variance_statistic_lower_bound`: the variance is at least `∑ v, x v / (1 + x(N[v]))²`.
* `variance_statistic_eq_iff`: the exact list of graphs and statistics with equality.
* `variance_score_unit_*`: vertex scores of either sign and size at least one.
* `variance_covered_*`: the number of vertices in or next to `I`.
-/

open Finset
open scoped Classical
open DaviesKangOccupancy

noncomputable section
namespace HardCore
universe u
variable {V : Type u} [Fintype V] {ι : Type} [Fintype ι]

/-- `E |f(I) - E f(I)|²` for a vector-valued statistic. -/
def varianceStat (G : SimpleGraph V) (x : V → ℝ) (f : Finset V → ι → ℝ) : ℝ :=
  expect G x fun I => ∑ c, (f I c - expect G x (fun J => f J c)) ^ 2

/-- Inserting `v` moves `f` by at least one in the direction `e v`, whenever the larger set has
positive probability. -/
def UnitInsertions (G : SimpleGraph V) (x : V → ℝ) (f : Finset V → ι → ℝ) (e : V → ι → ℝ) :
    Prop :=
  ∀ v J, v ∉ J → G.IsIndepSet ((insert v J : Finset V) : Set V) → (∀ u ∈ insert v J, 0 < x u) →
    1 ≤ ∑ c, e v c * (f (insert v J) c - f J c)

variable (G : SimpleGraph V) {x : V → ℝ}

theorem varianceStat_eq (hx : ∀ v, 0 ≤ x v) (f : Finset V → ι → ℝ) :
    varianceStat G x f = varf f G x := by
  have hz := (Z_pos (G := G) hx).ne'
  rw [varianceStat, expect_eq, S_sum, sum_div, varf]
  apply sum_congr rfl
  intro c _
  have hm : S G x (fun _ => True) (fun I => f I c) = expect G x (fun J => f J c) * Z G x := by
    rw [expect_eq, div_mul_cancel₀ _ hz]
  rw [centered_eq G _ _ hm, mf, ← expect_eq G x (fun J => f J c), sub_div, mul_div_assoc,
    div_self hz, mul_one]

theorem mem_insert_irrel {α : Type*} (d₁ d₂ : DecidableEq α) {a b : α} {s : Finset α}
    (h : a ∈ @insert _ _ (@Finset.instInsert _ d₁) b s) :
    a ∈ @insert _ _ (@Finset.instInsert _ d₂) b s := by
  rwa [Subsingleton.elim d₂ d₁]

theorem inc_support {f : Finset V → ι → ℝ} {e : V → ι → ℝ} (hf : UnitInsertions G x f e) :
    Inc (fun J => f (J.map (inc x))) (fun w => e (inc x w)) (G.comap (inc x)) := by
  intro v J hv hJ
  have h := hf (inc x v) (J.map (inc x)) (by simpa using hv) (by
    rw [← indep_iff_isIndepSet, ← map_insert]
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
    exact hJ a' (mem_insert_irrel _ _ ha') b' (mem_insert_irrel _ _ hb') (by simpa using hab)) (by
    intro u hu
    rw [mem_insert] at hu
    rcases hu with rfl | hu
    · exact v.2
    · obtain ⟨w, _, rfl⟩ := mem_map.1 hu
      exact w.2)
  simpa [map_insert] using h

theorem statistic_gap (hx : ∀ v, 0 ≤ x v) {f : Finset V → ι → ℝ} {e : V → ι → ℝ}
    (he : ∀ v, ∑ c, e v c ^ 2 ≤ 1) (hf : UnitInsertions G x f e) :
    0 ≤ vgf f G x ∧ (vgf f G x = 0 ↔ Cluster (G.comap (inc x)) ∧
      Stat.Rigid (fun J => f (J.map (inc x))) (fun w => e (inc x w)) (G.comap (inc x))) := by
  rw [Stat.vgf_transport G (inc x) x (off_support hx) f]
  have h := Stat.main _ rfl (G.comap (inc x)) (x ∘ inc x) (fun J => f (J.map (inc x)))
    (fun w => e (inc x w)) inc_pos (fun w => he _) (inc_support G hf)
  refine ⟨h.1, fun h0 => ⟨h.2 h0, ?_⟩, fun h1 => ?_⟩
  · exact Stat.rigid_of_eq (h.2 h0) inc_pos (fun w => he _) (inc_support G hf) h0
  · exact Stat.eq_of_rigid h1.1 (fun w => (inc_pos w).le) h1.2

theorem vgf_eq (hx : ∀ v, 0 ≤ x v) (f : Finset V → ι → ℝ) :
    vgf f G x = varianceStat G x f - ∑ v, x v / (1 + closedSum G x v) ^ 2 := by
  rw [vgf, varianceStat_eq G hx, vb]
  simp only [closedSum_eq]

/-- **Main theorem, inequality.** -/
theorem variance_statistic_lower_bound (hx : ∀ v, 0 ≤ x v) {f : Finset V → ι → ℝ}
    {e : V → ι → ℝ} (he : ∀ v, ∑ c, e v c ^ 2 ≤ 1) (hf : UnitInsertions G x f e) :
    ∑ v, x v / (1 + closedSum G x v) ^ 2 ≤ varianceStat G x f := by
  have h := (statistic_gap G hx he hf).1
  rwa [vgf_eq G hx, sub_nonneg] at h

/-- **Main theorem, equality.** Vertices of activity zero play no role. On the others the graph is
a union of cliques, `e` is a unit vector that is constant on each clique, and `f` adds up the
directions of the chosen vertices. -/
theorem variance_statistic_eq_iff (hx : ∀ v, 0 ≤ x v) {f : Finset V → ι → ℝ}
    {e : V → ι → ℝ} (he : ∀ v, ∑ c, e v c ^ 2 ≤ 1) (hf : UnitInsertions G x f e) :
    varianceStat G x f = ∑ v, x v / (1 + closedSum G x v) ^ 2 ↔
      IsCliqueUnion (G.induce {v | 0 < x v}) ∧
      (∀ v, 0 < x v → ∑ c, e v c ^ 2 = 1) ∧
      (∀ u v, 0 < x u → 0 < x v → G.Adj u v → e u = e v) ∧
      ∀ I : Finset V, G.IsIndepSet (I : Set V) → (∀ v ∈ I, 0 < x v) →
        ∀ c, f I c = f ∅ c + ∑ v ∈ I, e v c := by
  have h := (statistic_gap G hx he hf).2
  rw [vgf_eq G hx, sub_eq_zero] at h
  rw [h, cliqueUnion_iff]
  have himg : ∀ I : Finset V, (∀ v ∈ I, 0 < x v) →
      ∃ J : Finset {v | 0 < x v}, I = J.map (inc x) := by
    intro I hI
    have hsub : I ⊆ univ.map (inc x) := fun v hv => mem_map.2 ⟨⟨v, hI v hv⟩, mem_univ _, rfl⟩
    obtain ⟨J, _, hJ⟩ := subset_map_iff.1 hsub
    exact ⟨J, hJ⟩
  have hind : ∀ J : Finset {v | 0 < x v},
      Indep (G.comap (inc x)) J ↔ G.IsIndepSet ((J.map (inc x) : Finset V) : Set V) := by
    intro J
    rw [← indep_iff_isIndepSet]
    constructor
    · intro hJ a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      exact hJ a' ha' b' hb' (by simpa using hab)
    · intro hJ a ha b hb hab
      exact hJ _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb) (by simpa using hab)
  constructor
  · rintro ⟨hC, hR⟩
    refine ⟨hC, fun v hv => hR.unit ⟨v, hv⟩, fun u v hu hv huv => hR.edge ⟨u, hu⟩ ⟨v, hv⟩ huv, ?_⟩
    intro I hI hpos c
    obtain ⟨J, rfl⟩ := himg I hpos
    have := hR.additive J ((hind J).2 hI) c
    simpa [sum_map] using this
  · rintro ⟨hC, hu, hedge, hadd⟩
    refine ⟨hC, Stat.rigid_of_additive (fun v => hu _ v.2)
      (fun u v huv => hedge _ _ u.2 v.2 huv) fun J hJ c => ?_⟩
    have h1 := hadd _ ((hind J).1 hJ) (fun u hu => by
      obtain ⟨w, _, rfl⟩ := mem_map.1 hu
      exact w.2) c
    simpa [sum_map] using h1

/-! ### Vertex scores of either sign -/

theorem varianceScore_eq_stat (w : V → ℝ) :
    varianceScore G x w = varianceStat (ι := Unit) G x (fun I _ => score w I) := by
  simp [varianceScore, varianceStat]

/-- The direction of a score. -/
def signOf (w : V → ℝ) (v : V) (_ : Unit) : ℝ := if 0 ≤ w v then 1 else -1

omit [Fintype V] in
theorem signOf_sq (w : V → ℝ) (v : V) : ∑ c, signOf w v c ^ 2 = 1 := by
  simp only [signOf, univ_unique, sum_singleton]; split_ifs <;> norm_num

omit [Fintype V] in
theorem signOf_mul (w : V → ℝ) (v : V) : signOf w v () * w v = |w v| := by
  unfold signOf
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

omit [Fintype V] in
theorem score_unitInsertions {w : V → ℝ} (hw : ∀ v, 0 < x v → 1 ≤ |w v|) :
    UnitInsertions (ι := Unit) G x (fun I _ => score w I) (signOf w) := by
  intro v J hv _ hpos
  have h1 := hw v (hpos v (mem_insert_self v J))
  rw [← signOf_mul] at h1
  simpa [score, sum_insert hv] using h1

/-- Scores of either sign and size at least one satisfy the bound for the size. -/
theorem variance_score_unit_lower_bound (hx : ∀ v, 0 ≤ x v) {w : V → ℝ}
    (hw : ∀ v, 0 < x v → 1 ≤ |w v|) :
    ∑ v, x v / (1 + closedSum G x v) ^ 2 ≤ varianceScore G x w := by
  rw [varianceScore_eq_stat]
  exact variance_statistic_lower_bound G hx (fun v => (signOf_sq w v).le)
    (score_unitInsertions G hw)

/-- Equality for scores of size at least one: a union of cliques on the positive support, with
every score `1` or every score `-1` on each clique. -/
theorem variance_score_unit_eq_iff (hx : ∀ v, 0 ≤ x v) {w : V → ℝ}
    (hw : ∀ v, 0 < x v → 1 ≤ |w v|) :
    varianceScore G x w = ∑ v, x v / (1 + closedSum G x v) ^ 2 ↔
      IsCliqueUnion (G.induce {v | 0 < x v}) ∧ (∀ v, 0 < x v → |w v| = 1) ∧
      ∀ u v, 0 < x u → 0 < x v → G.Adj u v → w u = w v := by
  rw [varianceScore_eq_stat, variance_statistic_eq_iff G hx (fun v => (signOf_sq w v).le)
    (score_unitInsertions G hw)]
  constructor
  · rintro ⟨hC, _, hedge, hadd⟩
    have hval : ∀ v, 0 < x v → w v = signOf w v () := by
      intro v hv
      have := hadd {v} (by simp) (by simpa using hv) ()
      simpa [score] using this
    refine ⟨hC, fun v hv => ?_, fun u v hu hv huv => ?_⟩
    · have h1 := signOf_mul w v
      have h2 := signOf_sq w v
      simp only [univ_unique, sum_singleton, PUnit.default_eq_unit] at h2
      rw [← h1, ← h2, sq, ← hval v hv]
    · rw [hval u hu, hval v hv, hedge u v hu hv huv]
  · rintro ⟨hC, habs, hedge⟩
    have hval : ∀ v, 0 < x v → signOf w v () = w v := by
      intro v hv
      have h1 := habs v hv
      unfold signOf
      split_ifs with h
      · rw [abs_of_nonneg h] at h1; exact h1.symm
      · rw [abs_of_neg (not_le.1 h)] at h1; linarith only [h1]
    refine ⟨hC, fun v _ => signOf_sq w v, fun u v hu hv huv => ?_, fun I _ hpos c => ?_⟩
    · funext c
      change signOf w u () = signOf w v ()
      rw [hval u hu, hval v hv, hedge u v hu hv huv]
    · change score w I = score w ∅ + ∑ v ∈ I, signOf w v ()
      rw [sum_congr rfl (fun v hv => hval v (hpos v hv))]
      simp [score]

/-! ### The number of covered vertices -/

/-- The number of vertices of `G` that lie in `I` or have a neighbor in `I`. -/
def coveredCount (G : SimpleGraph V) (I : Finset V) : ℕ :=
  (univ.filter fun u => u ∈ I ∨ ∃ v ∈ I, G.Adj v u).card

theorem covered_unitInsertions :
    UnitInsertions (ι := Unit) G x (fun I _ => (coveredCount G I : ℝ)) (fun _ _ => 1) := by
  intro v J hv hJ _
  simp only [univ_unique, sum_singleton, one_mul]
  have hlt : coveredCount G J < coveredCount G (insert v J) := by
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨v, by simp, ?_⟩
      simp only [mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
      refine ⟨hv, fun w hw hadj => ?_⟩
      exact hJ (by simp [hw]) (by simp) (G.ne_of_adj hadj) hadj
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rcases hu with hu | ⟨w, hw, hadj⟩
      · exact Or.inl (mem_insert_of_mem hu)
      · exact Or.inr ⟨w, mem_insert_of_mem hw, hadj⟩
  have : (coveredCount G J : ℝ) + 1 ≤ (coveredCount G (insert v J) : ℝ) := by exact_mod_cast hlt
  linarith

/-- The variance of the number of covered vertices satisfies the bound for the size. The number of
uncovered vertices has the same variance. -/
theorem variance_covered_lower_bound (hx : ∀ v, 0 ≤ x v) :
    ∑ v, x v / (1 + closedSum G x v) ^ 2 ≤
      expect G x fun I => ((coveredCount G I : ℝ) - expect G x fun J => (coveredCount G J : ℝ)) ^ 2 := by
  have h := variance_statistic_lower_bound G hx (by simp) (covered_unitInsertions G (x := x))
  simpa [varianceStat] using h

/-- Equality for covered vertices: every vertex of positive activity is isolated in `G`. -/
theorem variance_covered_eq_iff (hx : ∀ v, 0 ≤ x v) :
    (expect G x fun I => ((coveredCount G I : ℝ) - expect G x fun J => (coveredCount G J : ℝ)) ^ 2) =
      ∑ v, x v / (1 + closedSum G x v) ^ 2 ↔ ∀ v, 0 < x v → ∀ u, ¬ G.Adj v u := by
  have h := variance_statistic_eq_iff G hx (by simp) (covered_unitInsertions G (x := x))
  simp only [varianceStat, univ_unique, sum_singleton] at h
  rw [h]
  constructor
  · rintro ⟨_, _, _, hadd⟩ v hv u huv
    have h1 := hadd {v} (by simp) (by simpa using hv) ()
    have h0 : coveredCount G ∅ = 0 := by simp [coveredCount]
    rw [h0] at h1
    simp only [Nat.cast_zero, zero_add, sum_singleton] at h1
    have h2 : coveredCount G {v} = 1 := by exact_mod_cast h1
    rw [coveredCount, card_eq_one] at h2
    obtain ⟨a, ha⟩ := h2
    have hv' : v ∈ ({a} : Finset V) := by rw [← ha]; simp
    have hu' : u ∈ ({a} : Finset V) := by rw [← ha]; simp [huv]
    rw [mem_singleton] at hv' hu'
    exact G.ne_of_adj huv (hv'.trans hu'.symm)
  · intro hiso
    refine ⟨?_, by simp, by simp, ?_⟩
    · rw [← cliqueUnion_iff]
      intro u v w huv _ _
      exact (hiso u u.2 v huv).elim
    · intro I _ hpos c
      have h1 : coveredCount G I = I.card := by
        rw [coveredCount]; congr 1; ext u
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨?_, Or.inl⟩
        rintro (h | ⟨v, hv, hadj⟩)
        · exact h
        · exact (hiso v (hpos v hv) u hadj).elim
      have h0 : coveredCount G ∅ = 0 := by simp [coveredCount]
      rw [h1, h0]; simp

end HardCore
