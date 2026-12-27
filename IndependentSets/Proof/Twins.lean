import IndependentSets.Proof.Definitions

/- Adapted from Cinna Davis & OpenAI Codex, DaviesKangOccupancy
   (Extremal.lean, twins and no_extremal step 1, and Perturb.lean, bnd_twin).
   Upstream revision 7321bdbfad2d8114b73205d94ea99c337c31c0aa.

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
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]

section twins

variable {G : SimpleGraph V} {i j : V}

/-- the map identifying `j` with `i`. -/
private def VTwinProof_tw (i j : V) (u : V) : V := if u = j then i else u

omit [Fintype V] in
private theorem VTwinProof_tw_ne (hij : i ≠ j) (u : V) : VTwinProof_tw i j u ≠ j := by
  unfold VTwinProof_tw; split_ifs with h
  · exact hij
  · exact h

private theorem VTwinProof_twin_adj (_hij : G.Adj i j) (hnb : nb G i = nb G j) {b : V} (hbi : b ≠ i) (hbj : b ≠ j) :
    G.Adj j b ↔ G.Adj i b := by
  have := congrArg (fun s => b ∈ s) hnb
  simp only [mem_nb, eq_iff_iff, hbi, hbj, false_or] at this
  exact this.symm

private theorem VTwinProof_tw_adj (hij : G.Adj i j) (hnb : nb G i = nb G j) {a b : V} (hab : VTwinProof_tw i j a ≠ VTwinProof_tw i j b) :
    G.Adj a b ↔ G.Adj (VTwinProof_tw i j a) (VTwinProof_tw i j b) := by
  unfold VTwinProof_tw at hab ⊢
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp only [ha, hb, ite_true, ite_false] at hab ⊢
  · exact (hab rfl).elim
  · subst ha; exact VTwinProof_twin_adj hij hnb (Ne.symm hab) hb
  · subst hb
    rw [G.adj_comm, VTwinProof_twin_adj hij hnb hab ha, G.adj_comm]

private theorem VTwinProof_cluster_of_twin (hij : G.Adj i j) (hnb : nb G i = nb G j)
    (hC : Cluster (G.comap (Function.Embedding.subtype (fun v => v ≠ j)))) : Cluster G := by
  have hne : i ≠ j := G.ne_of_adj hij
  have key : ∀ {b}, b ≠ i → b ≠ j → (G.Adj j b ↔ G.Adj i b) :=
    fun hbi hbj => VTwinProof_twin_adj hij hnb hbi hbj
  intro u v w huv hvw huw
  have pair : ∀ a b, VTwinProof_tw i j a = VTwinProof_tw i j b → a ≠ b → (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    intro a b h hab
    unfold VTwinProof_tw at h
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp only [ha, hb, ite_true, ite_false] at h
    · exact (hab (ha.trans hb.symm)).elim
    · exact Or.inr ⟨ha, h.symm⟩
    · exact Or.inl ⟨h, hb⟩
    · exact (hab h).elim
  by_cases h1 : VTwinProof_tw i j u = VTwinProof_tw i j w
  · rcases pair u w h1 huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hij
    · exact hij.symm
  by_cases h2 : VTwinProof_tw i j u = VTwinProof_tw i j v
  · have hwu : w ≠ u := Ne.symm huw
    have hwv : w ≠ v := (G.ne_of_adj hvw).symm
    rcases pair u v h2 (G.ne_of_adj huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (key hwu hwv).1 hvw
    · exact (key hwv hwu).2 hvw
  by_cases h3 : VTwinProof_tw i j v = VTwinProof_tw i j w
  · have hu1 : u ≠ v := G.ne_of_adj huv
    rcases pair v w h3 (G.ne_of_adj hvw) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [G.adj_comm] at huv ⊢; exact (key hu1 huw).2 huv
    · rw [G.adj_comm] at huv ⊢; exact (key huw hu1).1 huv
  have a1 := (VTwinProof_tw_adj hij hnb h2).1 huv
  have a2 := (VTwinProof_tw_adj hij hnb h3).1 hvw
  have := hC ⟨VTwinProof_tw i j u, VTwinProof_tw_ne hne u⟩ ⟨VTwinProof_tw i j v, VTwinProof_tw_ne hne v⟩ ⟨VTwinProof_tw i j w, VTwinProof_tw_ne hne w⟩ a1 a2
    (fun h => h1 (congrArg Subtype.val h))
  exact (VTwinProof_tw_adj hij hnb h1).2 this

end twins

private theorem VTwinProof_sum_transport {W : Type u} [Fintype W] (f : W ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range f → x v = 0) : ∑ w, x (f w) = ∑ v, x v := by
  rw [← Finset.sum_map univ f x]
  apply sum_subset (subset_univ _)
  intro v _ hv
  apply hx
  rintro ⟨w, rfl⟩
  exact hv (mem_map_of_mem f (mem_univ w))

private theorem VTwinProof_vb_twin (G : SimpleGraph V) (x : V → ℝ) {i j : V} (hij : G.Adj i j)
    (hnb : nb G i = nb G j)
    (key : ∀ v, Function.update (Function.update x i (x i + x j)) j 0 v =
      x v + (if v = i then x j else 0) - (if v = j then x j else 0)) :
    vb G (Function.update (Function.update x i (x i + x j)) j 0) = vb G x := by
  have hne : i ≠ j := G.ne_of_adj hij
  rw [vb, vb]
  simp_rw [sN_twin G x hij hnb]
  have hs : sN G x i = sN G x j := by rw [sN, sN, hnb]
  have key2 : ∀ w, Function.update (Function.update x i (x i + x j)) j 0 w / (1 + sN G x w) ^ 2 =
      x w / (1 + sN G x w) ^ 2 + (if w = i then x j / (1 + sN G x i) ^ 2 else 0) -
        (if w = j then x j / (1 + sN G x j) ^ 2 else 0) := by
    intro w
    rw [key w]
    by_cases h1 : w = i
    · subst h1; simp [hne]; ring
    · by_cases h2 : w = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [sum_congr rfl (fun w _ => key2 w), sum_sub_distrib, sum_add_distrib, sum_ite_eq',
    sum_ite_eq', hs]
  simp

/-- Merge adjacent twins, then delete the resulting zero coordinate by transport. -/
theorem vt_twin : VTransport.{u} → VTwin.{u} := by
  intro transport V inst G x T c hx hT heq hnc hmin i j hij hnb
  have hne : i ≠ j := G.ne_of_adj hij
  apply hnc
  apply VTwinProof_cluster_of_twin hij hnb
  set x' := Function.update (Function.update x i (x i + x j)) j 0 with hx'
  set f := Function.Embedding.subtype (fun v : V => v ≠ j)
  have hval : ∀ v, x' v = x v + (if v = i then x j else 0) - (if v = j then x j else 0) := by
    intro v
    simp only [hx', Function.update]
    by_cases a : v = j
    · subst a; simp [Ne.symm hne]
    · by_cases b : v = i
      · subst b; simp [a]
      · simp [a, b]
  have hxr : ∀ v, v ∉ Set.range f → x' v = 0 := by
    intro v hv
    have : v = j := by
      by_contra h; exact hv ⟨⟨v, h⟩, rfl⟩
    subst this; simp [hx']
  have hsum : ∑ v, x' v = ∑ v, x v := by
    simp_rw [hval]; rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp
  apply hmin {v // v ≠ j} (G.comap f) (x' ∘ f)
  · exact Fintype.card_subtype_lt (p := fun v => v ≠ j) (x := j) (by simp)
  · intro w
    have hw : (w : V) ≠ j := w.2
    change 0 < x' w
    rw [hval]
    by_cases b : (w : V) = i
    · simp [b, hne]; exact add_pos (hx i) (hx j)
    · simp [b, hw, hx]
  · change ∑ w, x' (f w) ≤ T
    rw [VTwinProof_sum_transport f x' hxr, hsum]; exact hT
  · rw [← transport G f x' hxr, hx', vg, VTwinProof_vb_twin G x hij hnb hval]
    rw [var, Y2, Y, Z, S_twin G x hij hnb (fun n => (n : ℝ) ^ 2),
      S_twin G x hij hnb (fun n => (n : ℝ)), S_twin G x hij hnb (fun _ => 1)]
    exact heq

-- A two-vertex clique really has twins, so the noncluster hypothesis matters.
-- Deleting the second vertex after merging must lift Cluster back to the edge.
example : Cluster (⊤ : SimpleGraph Bool) := by
  apply VTwinProof_cluster_of_twin (i := false) (j := true) (by simp)
  · ext v
    cases v <;> simp [mem_nb]
  · intro u v w _ _ huw
    apply False.elim
    apply huw
    apply Subtype.ext
    have hu := u.property
    have hw := w.property
    simp at hu hw
    exact hu.trans hw.symm


end DaviesKangOccupancy
