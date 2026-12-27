import IndependentSets.HardCoreVariance
import IndependentSets.Proof.TopEquality

/-!
# The two largest sizes of an independent set

Proposition 8 of the paper *A degree-sequence lower bound for hard-core variance*:
`top_sizes_lower_bound` and `top_sizes_eq_iff`, and for numbers of independent sets
`top_sizes_count_lower_bound` and `top_sizes_count_eq_iff`.
-/

open Finset
open scoped Classical

noncomputable section
namespace HardCore
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) {x : V → ℝ}

/-- Total weight of the independent sets of size `k`. -/
def levelWeight (G : SimpleGraph V) (x : V → ℝ) (k : ℕ) : ℝ :=
  ∑ I ∈ (independentSets G).filter (fun I => I.card = k), ∏ i ∈ I, x i

/-- **Proposition 8**, inequality. `G.indepNum` is the largest size of an independent set. -/
theorem top_sizes_lower_bound (hx : ∀ v, 0 < x v) (h : 0 < G.indepNum) :
    ∑ v, x v / closedSum G x v ^ 2 ≤
      levelWeight G x (G.indepNum - 1) / levelWeight G x G.indepNum :=
  TopSizes.graph_top G hx h

/-- **Proposition 8**, equality. -/
theorem top_sizes_eq_iff (hx : ∀ v, 0 < x v) (h : 0 < G.indepNum) :
    levelWeight G x (G.indepNum - 1) / levelWeight G x G.indepNum =
      ∑ v, x v / closedSum G x v ^ 2 ↔ IsCliqueUnion G := by
  constructor
  · intro e
    exact (cliqueUnion_iff G).1 (TopSizes.graph_top_cluster G hx h e)
  · intro hG
    have hn : TopSizes.nice G x := by
      intro i j hr hij
      exact hG i j (hr.map (SimpleGraph.Embedding.induce _).toHom) (fun e => hij (Subtype.ext e))
    have e := TopSizes.cluster_ratio (TopSizes.rank_positive G hx) hn
    rw [TopSizes.ratio, ite_eq_left (Nat.succ_le_of_lt h)] at e
    exact e

theorem levelWeight_one (k : ℕ) : levelWeight G (fun _ => 1) k =
    (((independentSets G).filter fun I => I.card = k).card : ℝ) := by
  simp [levelWeight]

theorem closedSum_one (v : V) : closedSum G (fun _ => 1) v = (G.degree v : ℝ) + 1 := by
  rw [closedSum_common, mul_one]

/-- **Proposition 8** for numbers of independent sets, inequality. -/
theorem top_sizes_count_lower_bound (h : 0 < G.indepNum) :
    ∑ v, 1 / ((G.degree v : ℝ) + 1) ^ 2 ≤
      (((independentSets G).filter fun I => I.card = G.indepNum - 1).card : ℝ) /
        (((independentSets G).filter fun I => I.card = G.indepNum).card : ℝ) := by
  have e := top_sizes_lower_bound G (x := fun _ => 1) (fun _ => one_pos) h
  simpa only [levelWeight_one, closedSum_one] using e

/-- **Proposition 8** for numbers of independent sets, equality. -/
theorem top_sizes_count_eq_iff (h : 0 < G.indepNum) :
    (((independentSets G).filter fun I => I.card = G.indepNum - 1).card : ℝ) /
        (((independentSets G).filter fun I => I.card = G.indepNum).card : ℝ) =
      ∑ v, 1 / ((G.degree v : ℝ) + 1) ^ 2 ↔ IsCliqueUnion G := by
  have e := top_sizes_eq_iff G (x := fun _ => 1) (fun _ => one_pos) h
  simpa only [levelWeight_one, closedSum_one] using e

end HardCore
