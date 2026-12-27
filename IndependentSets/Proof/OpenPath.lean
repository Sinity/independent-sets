import IndependentSets.Proof.PathBounds

/- Feasibility and three-coordinate estimates adapted from Extremal.lean,
   Cinna Davis and OpenAI Codex (upstream revision 7321bdbfad2d8114b73205d94ea99c337c31c0aa).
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

private theorem VPathProof_total {V : Type u} [Fintype V] (x : V → ℝ)
    (i j k : V) {a b : ℝ} (hab : a + b = 1) (s : ℝ) :
    ∑ v, vshift x (vdir i j k a b) s v = ∑ v, x v := by
  have hz : ∑ v, vdir i j k a b v = 0 := by
    simp [vdir, sum_add_distrib]
    linarith only [hab]
  unfold vshift
  rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]

private theorem VPathProof_step {V : Type u} [Fintype V] {x : V → ℝ}
    (hx : ∀ v, 0 < x v) {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∃ t : ℝ, 0 < t ∧ (∀ v, 0 < vshift x (vdir i j k a b) t v) ∧
      ∀ v, 0 < vshift x (vdir i j k a b) (-t) v := by
  have hbd : ∀ v, |vdir i j k a b v| ≤ 1 := by
    intro v
    by_cases hi : v = i
    · subst v
      simp [vdir, hij, hik, abs_of_pos ha]
      linarith only [hab, hb]
    by_cases hj : v = j
    · subst v
      simp [vdir, hi, hjk]
    by_cases hk : v = k
    · subst v
      simp [vdir, hi, hj, abs_of_pos hb]
      linarith only [hab, ha]
    simp [vdir, hi, hj, hk]
  obtain ⟨m, -, hm⟩ := exists_min_image univ x ⟨j, mem_univ j⟩
  have ht := half_pos (hx m)
  have hlt : ∀ v, x m / 2 < x v :=
    fun v => (half_lt_self (hx m)).trans_le (hm v (mem_univ v))
  refine ⟨x m / 2, ht, ?_, ?_⟩
  · intro v
    unfold vshift
    nlinarith only [hlt v, mul_le_mul_of_nonneg_left (abs_le.mp (hbd v)).1 ht.le]
  · intro v
    unfold vshift
    nlinarith only [hlt v, mul_le_mul_of_nonneg_left (abs_le.mp (hbd v)).2 ht.le]

theorem vt_path : VGain.{u} → VLoss.{u} → VPath.{u} := by
  intro gain loss V inst G x T c hx hT hmin heq i j k hij hjk hnon hik hedge a b ha hb hab hvac
  obtain ⟨t, ht, hp, hm⟩ := VPathProof_step hx (G.ne_of_adj hij) (G.ne_of_adj hjk) hik ha hb hab
  obtain ⟨hL, hgain⟩ := gain hx hij hjk hnon hik ha hb hab ht hp hm
  have hcost : var G x - var (addEdge G i k) x ≤ vb G x - vb (addEdge G i k) x := by
    unfold vg at heq hedge
    linarith only [heq, hedge]
  have hloss := loss hx hij hjk hnon hik ha hb hab ht hp hm hvac _ hL hcost
  have hpos := hmin _ hp ((VPathProof_total x i j k hab t).trans_le hT)
  have hneg := hmin _ hm ((VPathProof_total x i j k hab (-t)).trans_le hT)
  apply (not_le_of_gt (hloss.trans_lt hgain))
  -- Compare the centered differences at the same two feasible points.
  apply mul_le_mul_of_nonneg_left _ (mul_pos (hx i) (hx k)).le
  unfold vg at hpos hneg heq
  linarith only [hpos, hneg, heq]

-- At the full middle activity the positive shift hits zero, outside hmin.
example {V : Type u} (x : V → ℝ) {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (a b : ℝ) :
    vshift x (vdir i j k a b) (x j) j = 0 := by
  simp [vshift, vdir, hij.symm, hjk]

end DaviesKangOccupancy
