import IndependentSets.Variance

/-! Zhang–Xu, arXiv:2604.01717, Theorem 1.3, from the degree-sequence bound.
    The variance fraction is the size variance divided by the order of the graph. -/
namespace DaviesKangOccupancy
open Finset
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem clique_components_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    (∀ v, G.IsNClique (d + 1) (univ.filter (G.Reachable v))) ↔
    (∀ v, G.degree v = d) ∧ (∀ v w, G.Reachable v w → v ≠ w → G.Adj v w) := by
  have size (h : ∀ v w, G.Reachable v w → v ≠ w → G.Adj v w) (v : V) :
      (univ.filter (G.Reachable v)).card = G.degree v + 1 := by
    have e : univ.filter (G.Reachable v) = insert v (G.neighborFinset v) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · intro r
        exact or_iff_not_imp_left.mpr fun ne => h v w r (Ne.symm ne)
      · rintro (rfl | a)
        · exact .rfl
        · exact a.reachable
    rw [e, card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
  constructor
  · intro hc
    have h : ∀ v w, G.Reachable v w → v ≠ w → G.Adj v w := by
      intro v w r ne
      exact (hc v).isClique (show v ∈ univ.filter (G.Reachable v) by simp)
        (show w ∈ univ.filter (G.Reachable v) by simp [r]) ne
    exact ⟨fun v => Nat.add_right_cancel ((size h v).symm.trans (hc v).card_eq), h⟩
  · rintro ⟨hd,h⟩ v
    refine ⟨?_, by rw [size h v, hd v]⟩
    intro a ha b hb ne
    exact h a b (((mem_filter.mp ha).2).symm.trans (mem_filter.mp hb).2) ne

/-- At every positive common fugacity equality holds precisely for disjoint
unions of copies of the complete graph of order one more than the maximum degree. -/
theorem variance_maxDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 < lam) :
    let A := univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
    let z := ∑ I ∈ A, lam ^ I.card
    let m := (∑ I ∈ A, (I.card : ℝ) * lam ^ I.card) / z
    let variance := (∑ I ∈ A, (I.card : ℝ)^2 * lam ^ I.card) / z - m^2
    let fraction := variance / (Fintype.card V : ℝ)
    let bound := lam / (1 + ((G.maxDegree : ℝ) + 1) * lam)^2
    bound ≤ fraction ∧ (fraction = bound ↔
      ∀ v, G.IsNClique (G.maxDegree + 1) (univ.filter (G.Reachable v))) := by
  intro A z m variance fraction bound
  let f := fun d : ℕ => lam / (1 + ((d : ℝ) + 1) * lam)^2
  have strict : StrictAnti f := by
    intro a b hab
    unfold f
    apply div_lt_div_of_pos_left hlam (by positivity)
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (add_lt_add_left (Nat.cast_lt.mpr hab) _) hlam) _
  have pt (v : V) (_ : v ∈ univ) : bound ≤ f (G.degree v) :=
    strict.antitone (G.degree_le_maxDegree v)
  have hc : (∑ _ : V, bound) = bound * (Fintype.card V : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  have lower := sum_le_sum pt
  have seq : (∑ v, f (G.degree v)) ≤ variance ∧
      (variance = (∑ v, f (G.degree v)) ↔ ∀ a b, G.Reachable a b → a ≠ b → G.Adj a b) :=
    variance_common G hlam
  change bound ≤ variance / _ ∧ (variance / _ = bound ↔ _)
  rw [le_div_iff₀ hn, div_eq_iff hn.ne', ← hc, clique_components_iff]
  refine ⟨lower.trans seq.1, ?_⟩
  constructor
  · intro eq
    have tight := lower.antisymm (seq.1.trans_eq eq)
    refine ⟨fun v => ?_, seq.2.mp (eq.trans tight)⟩
    exact strict.injective (((sum_eq_sum_iff_of_le pt).mp tight) v (mem_univ v)).symm
  · rintro ⟨hd, h⟩
    exact (seq.2.mpr h).trans (sum_congr rfl fun v _ => congrArg f (hd v))


/-- The zero-degree boundary includes the one-vertex graph. -/
theorem variance_edgeless [Nonempty V] {lam : ℝ} (hlam : 0 < lam) :
    let G : SimpleGraph V := ⊥
    let A := univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
    let z := ∑ I ∈ A, lam ^ I.card
    let m := (∑ I ∈ A, (I.card : ℝ) * lam ^ I.card) / z
    let variance := (∑ I ∈ A, (I.card : ℝ)^2 * lam ^ I.card) / z - m^2
    variance / (Fintype.card V : ℝ) = lam / (1 + lam)^2 := by
  have h := (variance_maxDegree (⊥ : SimpleGraph V) hlam).2
  rw [clique_components_iff] at h
  have he := h.mpr ⟨by simp, fun v w r ne => (ne (SimpleGraph.reachable_bot.mp r)).elim⟩
  simpa only [SimpleGraph.maxDegree_bot_eq_zero, Nat.cast_zero, zero_add, one_mul] using he

end DaviesKangOccupancy
