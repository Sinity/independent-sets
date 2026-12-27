import IndependentSets.Proof.Definitions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-
Adapted from Cinna Davis and OpenAI Codex, DaviesKangOccupancy/Final.lean
(occ_ge_bnd_pos) and DaviesKangOccupancy.lean (common activity),
1337isnot1337/solved-conjectures at 7321bdbfad2d8114b73205d94ea99c337c31c0aa.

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

theorem vt_result : VCluster.{u} → VExists.{u} → VTwin.{u} → VOrdered.{u} →
    VStrict.{u} → VResult.{u} := by
  intro cluster existsMin twin ordered strict V _ G x hx
  by_cases hcl : Cluster G
  · have he := cluster G x (fun v => (hx v).le) hcl
    exact ⟨he.ge, fun _ => hcl, fun _ => he⟩
  suffices h : 0 < vg G x from ⟨h.le, fun he => (h.ne' he).elim, fun hc => (hcl hc).elim⟩
  by_contra! hbad
  obtain ⟨c, hc, hgood, W₀, _, hW₀, G₁, x₁, hx₁, hT₁, heq₁, hnc₁⟩ :=
    existsMin G x hx hbad hcl
  -- All activities are positive, so order is support size. Keep the same
  -- budget and minimum value when searching for a smallest noncluster.
  set T := ∑ v, x v
  set n := Fintype.card V
  let P : ℕ → Prop := fun m => ∃ (W : Type u) (_ : Fintype W), Fintype.card W = m ∧
    ∃ (H : SimpleGraph W) (y : W → ℝ), (∀ v, 0 < y v) ∧ ∑ v, y v ≤ T ∧
      vg H y = c ∧ ¬ Cluster H
  have hP : ∃ m, P m := ⟨_, W₀, inferInstance, rfl, G₁, x₁, hx₁, hT₁, heq₁, hnc₁⟩
  have hle : Nat.find hP ≤ n :=
    le_trans (Nat.find_min' hP ⟨W₀, inferInstance, rfl, G₁, x₁, hx₁, hT₁, heq₁, hnc₁⟩) hW₀
  obtain ⟨W, _, hcard, H, y, hy, hT, heq, hnc⟩ := Nat.find_spec hP
  have ht : ∀ i j, H.Adj i j → nb H i ≠ nb H j := by
    apply twin hy hT heq hnc
    intro W' _ H' y' hlt hy' hT' heq'
    by_contra hnc'
    exact Nat.find_min hP (hcard ▸ hlt) ⟨W', inferInstance, rfl, H', y', hy', hT', heq', hnc'⟩
  obtain ⟨hne, hpath⟩ := ordered hy hT (hgood W (hcard.le.trans hle)) heq ht
  exact (strict hy hnc hne hpath).not_ge (heq.le.trans hc)

variable {V : Type u}

private theorem VResultProof_reachable (G : SimpleGraph V) :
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

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem VResultProof_sum (lam : ℝ) (φ : ℕ → ℝ) :
    S G (fun _ => lam) (fun _ => True) (fun I => φ I.card) =
      ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
        φ I.card * lam ^ I.card := by
  rw [S_def, sum_filter]
  apply sum_congr rfl
  intro I _
  by_cases h : Indep G I <;> simp [h, (indep_iff_isIndepSet G I).symm, wt, mul_comm]

private theorem VResultProof_degree (lam : ℝ) (v : V) :
    sN G (fun _ => lam) v = ((G.degree v : ℝ) + 1) * lam := by
  have hn : nb G v = insert v (G.neighborFinset v) := by
    ext u; simp [mem_nb, SimpleGraph.mem_neighborFinset]
  rw [sN, hn, sum_insert (by simp), sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul, add_mul, one_mul, add_comm]

/-- At common positive activity, equality means every component is complete. -/
theorem vt_common (hr : VResult.{u}) (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 < lam) :
    let A := univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
    let z := ∑ I ∈ A, lam ^ I.card
    let m := (∑ I ∈ A, (I.card : ℝ) * lam ^ I.card) / z
    let variance := (∑ I ∈ A, (I.card : ℝ)^2 * lam ^ I.card) / z - m^2
    let bound := ∑ v, lam / (1 + ((G.degree v : ℝ) + 1) * lam)^2
    bound ≤ variance ∧ (variance = bound ↔ ∀ u v, G.Reachable u v → u ≠ v → G.Adj u v) := by
  have h := hr G (fun _ => lam) (fun _ => hlam)
  rw [vg, sub_nonneg, sub_eq_zero, VResultProof_reachable] at h
  unfold var Y2 Y Z vb at h
  rw [VResultProof_sum G lam (fun n => (n : ℝ)^2),
      VResultProof_sum G lam (fun n => (n : ℝ)),
      VResultProof_sum G lam (fun _ => (1 : ℝ))] at h
  simp only [one_mul, VResultProof_degree] at h
  exact h

-- Empty graph on zero vertices: both moments and the bound vanish directly.
example (lam : ℝ) : vg (⊥ : SimpleGraph (Fin 0)) (fun _ => lam) = 0 := by
  have hc : ∀ I : Finset (Fin 0), I.card = 0 := by
    intro I
    rw [Subsingleton.elim I ∅, card_empty]
  simp [vg, vb, var, Y2, Y, S, hc]

end DaviesKangOccupancy
