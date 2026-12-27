import IndependentSets.Proof.Definitions

/-
Adapted from edge_vac_ne and no_between in Extremal.lean by
Cinna Davis and OpenAI Codex (solved-conjectures, 7321bdbfad2d8114b73205d94ea99c337c31c0aa).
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
namespace DaviesKangOccupancy
universe u

namespace VOrderedProof
variable {V : Type u}

private theorem vdir_off {i j k v : V} (a c : ℝ) (hi : v ≠ i) (hj : v ≠ j) (hk : v ≠ k) :
    vdir i j k a c v = 0 := by simp [vdir, hi, hj, hk]

private theorem vdir_i {i j k : V} (a c : ℝ) (hij : i ≠ j) (hik : i ≠ k) : vdir i j k a c i = a := by
  simp [vdir, hij, hik]

private theorem vdir_j {i j k : V} (a c : ℝ) (hij : i ≠ j) (hjk : j ≠ k) : vdir i j k a c j = -1 := by
  simp [vdir, hij.symm, hjk]

private theorem vdir_k {i j k : V} (a c : ℝ) (hik : i ≠ k) (hjk : j ≠ k) : vdir i j k a c k = c := by
  simp [vdir, hik.symm, hjk.symm]

private theorem sN_vdir [Fintype V] (G : SimpleGraph V) (i j k : V) (a c : ℝ) (w : V) :
    sN G (vdir i j k a c) w =
      (if i ∈ nb G w then a else 0) + (if j ∈ nb G w then -1 else 0) +
        (if k ∈ nb G w then c else 0) := by
  simp [sN, vdir, sum_add_distrib]

private theorem exists_distinguish [Fintype V] {G : SimpleGraph V} {i j : V} (hij : G.Adj i j)
    (hne : nb G i ≠ nb G j) :
    ∃ w, w ≠ i ∧ w ≠ j ∧ ¬ (i ∈ nb G w ↔ j ∈ nb G w) := by
  have : ∃ w, ¬ (w ∈ nb G i ↔ w ∈ nb G j) := by
    by_contra hc; push Not at hc; exact hne (Finset.ext hc)
  obtain ⟨w, hw⟩ := this
  have hi1 : i ∈ nb G i := self_mem_nb G i
  have hi2 : i ∈ nb G j := mem_nb.2 (Or.inr hij.symm)
  have hj1 : j ∈ nb G i := mem_nb.2 (Or.inr hij)
  have hj2 : j ∈ nb G j := self_mem_nb G j
  refine ⟨w, ?_, ?_, ?_⟩
  · rintro rfl; exact hw ⟨fun _ => hi2, fun _ => hi1⟩
  · rintro rfl; exact hw ⟨fun _ => hj2, fun _ => hj1⟩
  · rwa [mem_nb_comm (u := i), mem_nb_comm (u := j)]

private theorem vdir_abs_le {i j k : V} {a c : ℝ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : |a| ≤ 1) (hc : |c| ≤ 1) (v : V) : |vdir i j k a c v| ≤ 1 := by
  by_cases hvi : v = i
  · subst hvi; rw [vdir_i a c hij hik]; exact ha
  by_cases hvj : v = j
  · subst hvj; rw [vdir_j a c hij hjk]; norm_num
  by_cases hvk : v = k
  · subst hvk; rw [vdir_k a c hik hjk]; exact hc
  rw [vdir_off a c hvi hvj hvk]; simp

end VOrderedProof

open VOrderedProof in
set_option maxHeartbeats 1200000 in
/-- At a twin-free variance-gap minimum, vacancies differ across edges
and no two consecutive edges have strictly increasing vacancies. -/
theorem vt_ordered : VClique.{u} → VPath.{u} → VOrdered.{u} := by
  intro hcl hpath V inst G x T c hx hT hgood heq htw
  constructor
  · intro i j hij he
    have hne : i ≠ j := G.ne_of_adj hij
    have hZ := Z_pos (G := G) (fun v => (hx v).le)
    have hZv : Zv G x i = Zv G x j := by
      have : Zv G x i / Z G x = Zv G x j / Z G x := he
      field_simp at this; linarith
    obtain ⟨w, hwi, hwj, hw⟩ := exists_distinguish hij (htw i j hij)
    refine hcl hx hT (hgood G) heq {i, j} ?_ (vdir i j j 1 0) ?_ ?_ ?_ ?_ ?_
    · intro u hu v hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hij
      · exact hij.symm
      · exact (huv rfl).elim
    · intro v hv
      simp only [mem_insert, mem_singleton, not_or] at hv
      simp [vdir, hv.1, hv.2]
    · rw [sum_pair hne]; simp [vdir, hne, hne.symm]
    · rw [sum_pair hne]; simp [vdir, hne, hne.symm, hZv]
    · intro v; simp only [vdir]; split_ifs <;> norm_num
    · refine ⟨w, by simp [hwi, hwj], ?_⟩
      rw [sN_vdir]
      by_cases hi : i ∈ nb G w <;> by_cases hj : j ∈ nb G w <;> simp_all
  · intro i j k hij hjk hik' h1 h2
    have hne_ij : i ≠ j := G.ne_of_adj hij
    have hne_jk : j ≠ k := G.ne_of_adj hjk
    set ai := vac G x i
    set aj := vac G x j
    set ak := vac G x k
    have hd : 0 < ak - ai := by linarith
    set hi := (ak - aj) / (ak - ai) with hhi
    set hk := (aj - ai) / (ak - ai) with hhk
    have hi0 : 0 < hi := div_pos (by linarith) hd
    have hk0 : 0 < hk := div_pos (by linarith) hd
    have hs : hi + hk = 1 := by rw [hhi, hhk]; field_simp; ring
    have hvac : hi * ai - aj + hk * ak = 0 := by rw [hhi, hhk]; field_simp; ring
    by_cases hik : G.Adj i k
    · have hZ := Z_pos (G := G) (fun v => (hx v).le)
      have e : ∀ v, Zv G x v = vac G x v * Z G x := fun v => (div_mul_cancel₀ _ hZ.ne').symm
      obtain ⟨w, hwi, hwj, hw⟩ := exists_distinguish hij (htw i j hij)
      have hwk : w ≠ k := by
        rintro rfl
        exact hw ⟨fun _ => mem_nb.2 (Or.inr hjk.symm), fun _ => mem_nb.2 (Or.inr hik.symm)⟩
      have hiQ : i ∉ ({j, k} : Finset V) := by simp [hne_ij, hik']
      refine hcl hx hT (hgood G) heq {i, j, k} ?_ (vdir i j k hi hk)
        ?_ ?_ ?_ ?_ ?_
      · intro u hu v hv huv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact (huv rfl).elim | assumption | exact G.adj_symm ‹_›
      · intro v hv
        simp only [mem_insert, mem_singleton, not_or] at hv
        exact vdir_off _ _ hv.1 hv.2.1 hv.2.2
      · rw [sum_insert hiQ, sum_pair hne_jk, vdir_i _ _ hne_ij hik', vdir_j _ _ hne_ij hne_jk,
          vdir_k _ _ hik' hne_jk]; linarith
      · rw [sum_insert hiQ, sum_pair hne_jk, vdir_i _ _ hne_ij hik', vdir_j _ _ hne_ij hne_jk,
          vdir_k _ _ hik' hne_jk, e, e, e]
        linear_combination Z G x * hvac
      · exact vdir_abs_le hne_ij hik' hne_jk (by rw [abs_le]; constructor <;> linarith)
          (by rw [abs_le]; constructor <;> linarith)
      · refine ⟨w, by simp [hwi, hwj, hwk], ?_⟩
        rw [sN_vdir]
        by_cases a : i ∈ nb G w <;> by_cases b : j ∈ nb G w <;> by_cases c' : k ∈ nb G w <;>
          simp only [a, b, c', ite_true, ite_false] <;> first
            | (exfalso; exact hw ⟨fun _ => b, fun _ => a⟩)
            | (exfalso; exact hw ⟨fun h => (a h).elim, fun h => (b h).elim⟩)
            | (intro h0; linarith)
    · exact hpath hx hT (hgood G) heq hij hjk hik hik' (hgood _ x hx hT) hi0 hk0 hs hvac


-- Boundary: adjacent twins always have equal vacancy, for every activity vector.
example {V : Type u} [Fintype V] {G : SimpleGraph V} (x : V → ℝ)
    {i j : V} (htwin : nb G i = nb G j) : vac G x i = vac G x j := by
  unfold vac Zv
  rw [htwin]

end DaviesKangOccupancy
