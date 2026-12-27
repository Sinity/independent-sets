import Statistics.ClawFree
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Data.Sym.Sym2.Finsupp

/-!
# Random matchings

The independent sets of the line graph of `H` are the matchings of `H`, and line graphs are
claw-free. So the variance bound holds for sums of edge weights over a random matching.
-/

open Finset
open scoped Classical
open DaviesKangOccupancy

noncomputable section
namespace HardCore
universe u
variable {W : Type u} [Fintype W] (H : SimpleGraph W)

omit [Fintype W] in
/-- The independent sets of the line graph are the sets of pairwise disjoint edges. -/
theorem lineGraph_isIndepSet_iff (M : Set H.edgeSet) :
    H.lineGraph.IsIndepSet M ↔
      ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v : W, v ∈ (e : Sym2 W) → v ∉ (e' : Sym2 W) := by
  constructor
  · intro h e he e' he' hne v hv hv'
    exact h he he' hne ⟨hne, v, hv, hv'⟩
  · rintro h e he e' he' hne ⟨-, v, hv, hv'⟩
    exact h e he e' he' hne v hv hv'

omit [Fintype W] in
theorem clawFree_lineGraph : ClawFree H.lineGraph := by
  rintro ⟨c, hc⟩ a b d ⟨-, p, hp, hpa⟩ ⟨-, q, hq, hqb⟩ ⟨-, r, hr, hrd⟩ hab had hbd
  induction c using Sym2.ind with
  | _ u v =>
  have two : ∀ {t}, t ∈ s(u, v) → t = u ∨ t = v := fun h => Sym2.mem_iff.1 h
  rcases two hp with rfl | rfl <;> rcases two hq with rfl | rfl <;> rcases two hr with rfl | rfl
  · exact Or.inl ⟨hab, _, hpa, hqb⟩
  · exact Or.inl ⟨hab, _, hpa, hqb⟩
  · exact Or.inr (Or.inl ⟨had, _, hpa, hrd⟩)
  · exact Or.inr (Or.inr ⟨hbd, _, hqb, hrd⟩)
  · exact Or.inr (Or.inr ⟨hbd, _, hqb, hrd⟩)
  · exact Or.inr (Or.inl ⟨had, _, hpa, hrd⟩)
  · exact Or.inl ⟨hab, _, hpa, hqb⟩
  · exact Or.inl ⟨hab, _, hpa, hqb⟩

/-- Sum of the activities of the edges at `v`. -/
def edgesAt (x : H.edgeSet → ℝ) (v : W) : ℝ := ∑ e : H.edgeSet, if v ∈ (e : Sym2 W) then x e else 0

theorem closedSum_lineGraph (x : H.edgeSet → ℝ) {u v : W} (huv : s(u, v) ∈ H.edgeSet) :
    closedSum H.lineGraph x ⟨s(u, v), huv⟩ =
      edgesAt H x u + edgesAt H x v - x ⟨s(u, v), huv⟩ := by
  have hne : u ≠ v := H.ne_of_adj huv
  set e₀ : H.edgeSet := ⟨s(u, v), huv⟩ with he₀
  have h1 : x e₀ = ∑ e : H.edgeSet, if e = e₀ then x e else 0 := by simp
  rw [closedSum_eq, sN, edgesAt, edgesAt, h1, ← sum_add_distrib, ← sum_sub_distrib,
    nb, sum_filter]
  apply sum_congr rfl
  intro e _
  have hboth : u ∈ (e : Sym2 W) ∧ v ∈ (e : Sym2 W) ↔ e = e₀ := by
    rw [Sym2.mem_and_mem_iff hne, Subtype.ext_iff]
  have hadj : (e = e₀ ∨ H.lineGraph.Adj e₀ e) ↔ u ∈ (e : Sym2 W) ∨ v ∈ (e : Sym2 W) := by
    constructor
    · rintro (h | ⟨-, t, ht, hte⟩)
      · exact Or.inl (hboth.2 h).1
      · rcases Sym2.mem_iff.1 (show t ∈ s(u, v) from ht) with rfl | rfl
        · exact Or.inl hte
        · exact Or.inr hte
    · intro h
      by_cases he : e = e₀
      · exact Or.inl he
      · refine Or.inr ⟨Ne.symm he, ?_⟩
        rcases h with h | h
        · exact ⟨u, Sym2.mem_mk_left u v, h⟩
        · exact ⟨v, Sym2.mem_mk_right u v, h⟩
  by_cases h2 : u ∈ (e : Sym2 W) <;> by_cases h3 : v ∈ (e : Sym2 W)
  · rw [ite_eq_left (hadj.2 (Or.inl h2)), ite_eq_left h2, ite_eq_left h3,
      ite_eq_left (hboth.1 ⟨h2, h3⟩)]; ring
  · rw [ite_eq_left (hadj.2 (Or.inl h2)), ite_eq_left h2, ite_eq_right h3,
      ite_eq_right fun h => h3 (hboth.2 h).2]; ring
  · rw [ite_eq_left (hadj.2 (Or.inr h3)), ite_eq_right h2, ite_eq_left h3,
      ite_eq_right fun h => h2 (hboth.2 h).1]; ring
  · rw [ite_eq_right fun h => (hadj.1 h).elim h2 h3, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right fun h => h2 (hboth.2 h).1]; ring

/-- **Random matchings.** A matching `M` of `H` is chosen with probability proportional to
`∏ e ∈ M, x e`. The denominators are given by `closedSum_lineGraph`. -/
theorem variance_matching_lower_bound {x : H.edgeSet → ℝ} (hx : ∀ e, 0 ≤ x e)
    (w : H.edgeSet → ℝ) :
    ∑ e, x e * w e ^ 2 / (1 + closedSum H.lineGraph x e) ^ 2 ≤ varianceScore H.lineGraph x w :=
  variance_clawFree_lower_bound (clawFree_lineGraph H) hx w

end HardCore
