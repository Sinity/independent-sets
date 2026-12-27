import IndependentSets.Proof.Definitions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/- Adapted from Cinna Davis & OpenAI Codex, DaviesKangOccupancy
   (Basic.bnd_transport, Final.occ_ge_bnd and the top-level Mathlib translation),
   solved-conjectures 7321bdbfad2d8114b73205d94ea99c337c31c0aa.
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

/-- Zero extension preserves the variance gap, even for signed activities. -/
theorem vt_transport : VTransport.{u} := by
  intro V W _ _ G f x hx
  have hv : var G x = var (G.comap f) (x ∘ f) := by
    unfold var Y2 Y Z
    rw [S_card_transport G f x hx (fun n => (n : ℝ)^2),
        S_card_transport G f x hx (fun n => (n : ℝ)),
        S_card_transport G f x hx (fun _ => (1 : ℝ))]
  rw [vg, vg, hv, vb, vb]
  have hs : ∑ v, x v / (1 + sN G x v)^2 =
      ∑ v ∈ univ.map f, x v / (1 + sN G x v)^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv'
    rw [hx v (fun ⟨w, hw⟩ => hv' (hw ▸ mem_map_of_mem f (mem_univ w))), zero_div]
  rw [hs, sum_map]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [sN_transport G f x hx w]
  rfl

variable {V : Type u} [Fintype V]

omit [Fintype V] in
private theorem VTransportProof_reachable (G : SimpleGraph V) :
    Cluster G ↔ ∀ u v, G.Reachable u v → u ≠ v → G.Adj u v := by
  constructor
  · intro hC u v ⟨p⟩
    induction p with
    | nil => intro h; exact (h rfl).elim
    | @cons u a v hadj p ih =>
      intro huv
      by_cases hav : a = v
      · subst hav; exact hadj
      · exact hC u a v hadj (ih hav) huv
  · intro h u v w huv hvw huw
    exact h u w (huv.reachable.trans hvw.reachable) huw

private theorem VTransportProof_sum (G : SimpleGraph V) (x : V → ℝ) (φ : ℕ → ℝ) :
    S G x (fun _ => True) (fun I => φ I.card) =
      ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
        φ I.card * ∏ i ∈ I, x i := by
  rw [S_def, sum_filter]
  apply sum_congr rfl
  intro I _
  by_cases h : Indep G I <;> simp [h, (indep_iff_isIndepSet G I).symm, wt, mul_comm]

private theorem VTransportProof_nb (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    sN G x v = x v + ∑ u ∈ G.neighborFinset v, x u := by
  have : nb G v = insert v (G.neighborFinset v) := by
    ext u; simp [mem_nb, SimpleGraph.mem_neighborFinset]
  rw [sN, this, sum_insert (by simp)]

/-- Hard-core size variance for nonnegative activities, conditional on the
positive-activity theorem and transport. Equality tests only positive vertices. -/
theorem vt_weighted (hr : VResult.{u}) (ht : VTransport.{u})
    (G : SimpleGraph V) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    let A := univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
    let z := ∑ I ∈ A, ∏ i ∈ I, x i
    let m := (∑ I ∈ A, (I.card : ℝ) * ∏ i ∈ I, x i) / z
    let variance := (∑ I ∈ A, (I.card : ℝ)^2 * ∏ i ∈ I, x i) / z - m^2
    let bound := ∑ v, x v / (1 + (x v + ∑ u ∈ G.neighborFinset v, x u))^2
    let H := G.induce {v | 0 < x v}
    bound ≤ variance ∧ (variance = bound ↔ ∀ u v, H.Reachable u v → u ≠ v → H.Adj u v) := by
  let f := Function.Embedding.subtype (fun v : V => v ∈ {v | 0 < x v})
  have hoff : ∀ v, v ∉ Set.range f → x v = 0 := by
    intro v hv
    have : ¬ 0 < x v := fun h => hv ⟨⟨v, h⟩, rfl⟩
    exact le_antisymm (not_lt.1 this) (hx v)
  have h : 0 ≤ vg G x ∧ (vg G x = 0 ↔ Cluster (G.induce {v | 0 < x v})) := by
    rw [ht G f x hoff]
    exact hr (G.comap f) (x ∘ f) (fun w => w.2)
  rw [vg, sub_nonneg, sub_eq_zero, VTransportProof_reachable] at h
  unfold var Y2 Y Z vb at h
  rw [VTransportProof_sum G x (fun n => (n : ℝ)^2),
      VTransportProof_sum G x (fun n => (n : ℝ)),
      VTransportProof_sum G x (fun _ => (1 : ℝ))] at h
  simp only [one_mul, VTransportProof_nb] at h
  exact h

-- Empty positive support on an arbitrary ambient graph, without VResult.
example (G : SimpleGraph V) : vg G (fun _ => 0) = 0 := by
  let f := Function.Embedding.subtype (fun _ : V => False)
  rw [vt_transport G f _ (fun _ _ => rfl)]
  have : IsEmpty { _v : V // False } := ⟨fun v => v.2.elim⟩
  have hc : ∀ I : Finset { _v : V // False }, I.card = 0 := by
    intro I
    rw [Subsingleton.elim I ∅, card_empty]
  simp [vg, vb, var, Y2, Y, S, hc]

end DaviesKangOccupancy
