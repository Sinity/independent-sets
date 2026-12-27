/-
Adapted from Extremal.lean and Final.lean by Cinna Davis and OpenAI Codex,
solved-conjectures revision 7321bdbfad2d8114b73205d94ea99c337c31c0aa.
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
import IndependentSets.Proof.Definitions
import Mathlib.Topology.Order.Compact
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u

section
variable {V : Type u} [Fintype V]

private theorem VMinProof_sum_transport {W : Type u} [Fintype W] (f : W ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range f → x v = 0) : ∑ w, x (f w) = ∑ v, x v := by
  rw [← Finset.sum_map univ f x]
  apply sum_subset (subset_univ _)
  intro v _ hv
  apply hx
  rintro ⟨w, rfl⟩
  exact hv (mem_map_of_mem f (mem_univ w))

private theorem VMinProof_continuous_S (G : SimpleGraph V) (P : Finset V → Prop) (f : Finset V → ℝ) :
    Continuous fun x : V → ℝ => S G x P f := by
  unfold S wt
  fun_prop

private theorem VMinProof_continuous_sN (G : SimpleGraph V) (v : V) : Continuous fun x : V → ℝ => sN G x v := by
  unfold sN; fun_prop

private def VMinProof_Kset (δ T : ℝ) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ δ ≤ ∑ v, x v ∧ ∑ v, x v ≤ T}

private theorem VMinProof_isCompact_Kset (δ T : ℝ) : IsCompact (VMinProof_Kset (V := V) δ T) := by
  have hsum : Continuous fun x : V → ℝ => ∑ v, x v := by fun_prop
  have hcl : IsClosed (VMinProof_Kset (V := V) δ T) := by
    have h1 : IsClosed {x : V → ℝ | ∀ v, 0 ≤ x v} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    exact h1.inter ((isClosed_le continuous_const hsum).inter (isClosed_le hsum continuous_const))
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => T)) hcl
  intro x ⟨h0, _, hT⟩
  refine ⟨fun v => h0 v, fun v => ?_⟩
  exact le_trans (single_le_sum (fun w _ => h0 w) (mem_univ v)) hT

private theorem VMinProof_continuous (G : SimpleGraph V) (T : ℝ) :
    ContinuousOn (vg G) (VMinProof_Kset 0 T) := by
  have hz : ∀ x ∈ VMinProof_Kset (V := V) 0 T, Z G x ≠ 0 :=
    fun _ hx => (Z_pos hx.1).ne'
  have hZ : Continuous (Z G) := VMinProof_continuous_S G _ _
  have hY : Continuous (Y G) := VMinProof_continuous_S G _ _
  have hY2 : Continuous (Y2 G) := VMinProof_continuous_S G _ _
  unfold vg var vb
  apply ContinuousOn.sub
  · exact (hY2.continuousOn.div hZ.continuousOn hz).sub
      ((hY.continuousOn.div hZ.continuousOn hz).pow 2)
  · apply continuousOn_finsetSum
    intro v _
    apply ContinuousOn.div (continuous_apply v).continuousOn
      ((continuous_const.add (VMinProof_continuous_sN G v)).pow 2).continuousOn
    intro x hx
    exact pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx.1 v)).ne'

-- The zero vector remains feasible even when the budget is zero.
example (G : SimpleGraph V) : ContinuousWithinAt (vg G) (VMinProof_Kset 0 0) 0 := by
  apply VMinProof_continuous G 0
  simp [VMinProof_Kset]

end

/-- Minimize the variance gap, allowing zero coordinates in the compact domain. -/
theorem vt_min : VTransport.{u} → VCluster.{u} → VExists.{u} := by
  intro transport cluster V _ G₀ x₀ hx₀ hbad hnc
  set T := ∑ v, x₀ v
  set K := VMinProof_Kset (V := V) 0 T
  have hxK : x₀ ∈ K :=
    ⟨fun v => (hx₀ v).le, sum_nonneg fun v _ => (hx₀ v).le, le_rfl⟩
  have hmG : ∀ G : SimpleGraph V, ∃ m ∈ K, IsMinOn (vg G) K m := fun G =>
    (VMinProof_isCompact_Kset 0 T).exists_isMinOn ⟨x₀, hxK⟩ (VMinProof_continuous G T)
  choose m hmK hmmin using hmG
  obtain ⟨Gs, -, hGs⟩ := Finset.exists_min_image univ (fun G => vg G (m G)) univ_nonempty
  set xs := m Gs
  set c := vg Gs xs
  have hmin : ∀ G, ∀ x ∈ K, c ≤ vg G x := fun G _ hx =>
    le_trans (hGs G (mem_univ G)) (hmmin G hx)
  have hc := (hmin G₀ x₀ hxK).trans hbad
  refine ⟨c, hc, ?_, ?_⟩
  · -- Extend by zero to compare every smaller graph with the same minimum.
    intro W _ hW G x hx hT
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hW
    set y : V → ℝ := Function.extend e x 0
    have hcomp : y ∘ e = x := funext fun w => e.injective.extend_apply x 0 w
    have hoff : ∀ v, v ∉ Set.range e → y v = 0 := by
      intro v hv
      unfold y
      rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hv ⟨a, ha⟩)]
      rfl
    have hy : ∀ v, 0 ≤ y v := by
      intro v
      by_cases hv : v ∈ Set.range e
      · obtain ⟨w, rfl⟩ := hv
        exact (hx w).le.trans_eq (congrFun hcomp w).symm
      · rw [hoff v hv]
    have hs : ∑ v, y v = ∑ w, x w := by
      rw [← VMinProof_sum_transport e y hoff]
      exact sum_congr rfl fun w _ => congrFun hcomp w
    have h := hmin (G.map e) y ⟨hy, sum_nonneg fun v _ => hy v, hs.trans_le hT⟩
    rwa [transport (G.map e) e y hoff, SimpleGraph.comap_map_eq, hcomp] at h
  · -- At zero keep the original witness, since another minimizer may be a cluster.
    rcases hc.eq_or_lt with he | hl
    · exact ⟨V, inferInstance, le_rfl, G₀, x₀, hx₀, le_rfl,
        le_antisymm (hbad.trans he.ge) (hmin G₀ x₀ hxK), hnc⟩
    have hxs : xs ∈ K := hmK Gs
    set f := Function.Embedding.subtype (fun v : V => 0 < xs v)
    have hoff : ∀ v, v ∉ Set.range f → xs v = 0 := by
      intro v hv
      have : ¬ 0 < xs v := fun h => hv ⟨⟨v, h⟩, rfl⟩
      exact le_antisymm (not_lt.1 this) (hxs.1 v)
    have heq : vg (Gs.comap f) (xs ∘ f) = c := (transport Gs f xs hoff).symm
    refine ⟨{v // 0 < xs v}, inferInstance, Fintype.card_subtype_le _, Gs.comap f, xs ∘ f,
      fun w => w.2, ?_, heq, ?_⟩
    · exact (VMinProof_sum_transport f xs hoff).trans_le hxs.2.2
    · intro hcl
      exact hl.ne (heq.symm.trans (cluster _ _ (fun w => hxs.1 (f w)) hcl))

end DaviesKangOccupancy
