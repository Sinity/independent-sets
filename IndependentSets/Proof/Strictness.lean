import IndependentSets.Proof.Definitions
import Conjectures.DaviesKangOccupancy.Squares

/-
Adapted from no_extremal, steps 4, 6 and 7, by Cinna Davis and OpenAI Codex
(DaviesKangOccupancy/Extremal.lean, 7321bdbfad2d8114b73205d94ea99c337c31c0aa).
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

/-- On a noncluster graph with ordered vacancies the edge correction is strict. -/
theorem vt_strict : VStrict.{u} := by
  intro V inst G x hx hnc hE hB
  have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
  -- (4) the bipartition
  set U := univ.filter (fun i => ∀ j, G.Adj i j → vac G x j < vac G x i) with hU_def
  have hord : ∀ i j, G.Adj i j → i ∈ U → vac G x j < vac G x i := by
    intro i j hij hi
    rw [hU_def, mem_filter] at hi
    exact hi.2 j hij
  have hU : ∀ i j, G.Adj i j → (i ∈ U ↔ j ∉ U) := by
    intro i j hij
    constructor
    · intro hi hj
      have := hord i j hij hi
      have := hord j i hij.symm hj
      linarith
    · intro hj
      rw [hU_def, mem_filter] at hj ⊢
      push Not at hj
      obtain ⟨k, hjk, hk⟩ := hj (mem_univ j)
      have hk' : vac G x j < vac G x k := lt_of_le_of_ne hk (hE j k hjk)
      have hji : vac G x j < vac G x i := by
        rcases lt_or_gt_of_ne (hE i j hij) with h | h
        · exfalso
          refine hB i j k hij hjk ?_ h hk'
          rintro rfl; linarith
        · exact h
      refine ⟨mem_univ i, fun l hil => ?_⟩
      rcases lt_or_gt_of_ne (hE i l hil) with h | h
      · exfalso
        refine hB j i l hij.symm hil ?_ hji h
        rintro rfl; linarith
      · exact h
  -- (6) the variance lower bound
  obtain ⟨u0, v0, hedge⟩ : ∃ u v, G.Adj u v := by
    by_contra h
    push Not at h
    exact hnc (fun u v _ huv _ _ => (h u v huv).elim)
  have hZ := Z_pos (G := G) hx0
  have hvar_low := var_lower G hx0
  have hD : 0 < ∑ i, ∑ j, (if G.Adj i j then
      x i * x j * Zij G x i j * (vac G x i - vac G x j) ^ 2 else 0) := by
    have hterm : ∀ i j, 0 ≤ (if G.Adj i j then
        x i * x j * Zij G x i j * (vac G x i - vac G x j) ^ 2 else 0) := by
      intro i j
      split_ifs
      · have : 0 ≤ Zij G x i j := S_nonneg hx0 (fun _ _ _ => zero_le_one)
        have := hx0 i; have := hx0 j; positivity
      · exact le_refl 0
    apply sum_pos' (fun i _ => sum_nonneg (fun j _ => hterm i j))
    refine ⟨u0, mem_univ _, sum_pos' (fun j _ => hterm u0 j) ⟨v0, mem_univ _, ?_⟩⟩
    rw [ite_eq_left hedge]
    have : 1 ≤ Zij G x u0 v0 := S_one_ge hx0 ⟨disjoint_empty_left _, disjoint_empty_left _⟩
    have : 0 < (vac G x u0 - vac G x v0) ^ 2 := by
      have := hE u0 v0 hedge
      have : vac G x u0 - vac G x v0 ≠ 0 := sub_ne_zero.2 this
      positivity
    have := hx u0; have := hx v0
    positivity
  have hlow : ∑ i, x i * vac G x i ^ 2 < var G x := by
    apply lt_of_mul_lt_mul_left _ hZ.le
    exact (lt_add_of_pos_right _ (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hD)).trans_le hvar_low
  apply sub_pos.mpr
  unfold vb
  refine lt_of_eq_of_lt ?_ ((squares_comparison G hx U hU hord).trans_lt hlow)
  apply sum_congr rfl
  intro v _
  rw [one_div_pow, ← div_eq_mul_one_div]

end DaviesKangOccupancy
