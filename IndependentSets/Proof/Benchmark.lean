import IndependentSets.Proof.PathBounds

/- Edge insertion and sum manipulations adapted from Cinna Davis & OpenAI Codex,
DaviesKangOccupancy/Perturb.lean (MIT, notice below). The signed remainder
applies to all feasible increments.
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

private theorem VGainProof_rem {d y : ℝ} (hd : 0 < d) (hy : 0 < d+y) :
    1/(d+y)^2 - (1/d^2 - 2*y/d^3) =
      y^2 * (d + 2*(d+y)) / (d^3 * (d+y)^2) := by
  field_simp
  ring

private theorem VGainProof_tan {d y z : ℝ} (hd : 0 < d) (hy : 0 < d+y) (hz : 0 < z) :
    z * (1/d^2 - 2*y/d^3) ≤ z/(d+y)^2 := by
  rw [← mul_one_div z]
  apply mul_le_mul_of_nonneg_left _ hz.le
  apply sub_nonneg.mp
  rw [VGainProof_rem hd hy]
  positivity

private theorem VGainProof_row {d x h s t : ℝ} (hd : 0 < d)
    (hp : 0 < d+t*s) (hm : 0 < d+(-t)*s)
    (xp : 0 < x+t*h) (xm : 0 < x+(-t)*h) :
    -4*t^2*h*s / d^3 ≤ (x+t*h)/(d+t*s)^2 + (x+(-t)*h)/(d+(-t)*s)^2 - 2*(x/d^2) := by
  refine le_trans ?_ (sub_le_sub (add_le_add (VGainProof_tan hd hp xp) (VGainProof_tan hd hm xm)) le_rfl)
  apply le_of_eq
  ring

private theorem VGainProof_edge {d x y : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    0 < x/d^2 - x/(d+y)^2 ∧ x/d^2 - x/(d+y)^2 < 2*x*y/d^3 := by
  have hp := add_pos hd hy
  constructor
  · apply sub_pos.mpr
    exact div_lt_div_of_pos_left hx (by positivity) (by nlinarith)
  · have h : 1/d^2 - 2*y/d^3 < 1/(d+y)^2 := by
      apply sub_pos.mp
      rw [VGainProof_rem hd hp]
      positivity
    have hmul := mul_lt_mul_of_pos_left h hx
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]

variable {V : Type u} [Fintype V]

private theorem VGainProof_pair (f : V → ℝ) {i k : V} (hne : i ≠ k)
    (ho : ∀ w, w ≠ i → w ≠ k → f w = 0) : ∑ w, f w = f i + f k := by
  have hk : k ∈ univ.erase i := mem_erase.2 ⟨hne.symm, mem_univ k⟩
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hk]
  have hz : ∑ w ∈ (univ.erase i).erase k, f w = 0 := by
    apply sum_eq_zero
    intro w hw
    simp only [mem_erase] at hw
    exact ho w hw.2.1 hw.1
  rw [hz, zero_add, add_comm]

private theorem VGainProof_pos (G : SimpleGraph V) {x : V → ℝ}
    (hx : ∀ v, 0 < x v) (v : V) : 0 < 1 + sN G x v :=
  add_pos_of_pos_of_nonneg one_pos (sN_nonneg (fun w => (hx w).le) v)

private theorem VGainProof_second (G : SimpleGraph V) {x h : V → ℝ} {t : ℝ}
    (hx : ∀ v, 0 < x v) (hp : ∀ v, 0 < vshift x h t v) (hm : ∀ v, 0 < vshift x h (-t) v) :
    (∑ w, -4*t^2*h w*sN G h w / (1+sN G x w)^3) ≤
      vb G (vshift x h t) + vb G (vshift x h (-t)) - 2*vb G x := by
  rw [vb, vb, vb, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro w _
  have p := VGainProof_pos G hp w
  have m := VGainProof_pos G hm w
  unfold vshift at p m ⊢
  rw [sN_lin, ← add_assoc] at p m
  rw [sN_lin, sN_lin, ← add_assoc, ← add_assoc]
  exact VGainProof_row (VGainProof_pos G hx w) p m (hp w) (hm w)

private theorem VGainProof_drop {G : SimpleGraph V} {x : V → ℝ} {i k : V}
    (hx : ∀ v, 0 < x v) (hik : ¬ G.Adj i k) (hne : i ≠ k) :
    0 < vb G x - vb (addEdge G i k) x ∧
    vb G x - vb (addEdge G i k) x <
      2*x i*x k/(1+sN G x i)^3 + 2*x k*x i/(1+sN G x k)^3 := by
  have hki : k ∉ nb G i := fun h => (mem_nb.mp h).elim hne.symm hik
  have hik2 : i ∉ nb G k := fun h => hki (mem_nb_comm.mp h)
  have si : sN (addEdge G i k) x i = sN G x i + x k := by
    rw [sN, nb_addEdge_i hne, sum_insert hki, sN, add_comm]
  have sk : sN (addEdge G i k) x k = sN G x k + x i := by
    rw [sN, nb_addEdge_k hne, sum_insert hik2, sN, add_comm]
  have hi := VGainProof_edge (VGainProof_pos G hx i) (hx i) (hx k)
  have hk := VGainProof_edge (VGainProof_pos G hx k) (hx k) (hx i)
  unfold vb
  rw [← sum_sub_distrib, VGainProof_pair _ hne, si, sk, ← add_assoc, ← add_assoc]
  · exact ⟨add_pos hi.1 hk.1, add_lt_add hi.2 hk.2⟩
  · intro w hwi hwk
    simp only [sN, nb_addEdge_other hwi hwk, sub_self]

private theorem VGainProof_cross {G : SimpleGraph V} (x : V → ℝ) {i j k : V} {a b : ℝ} (t : ℝ)
    (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k) (hne : i ≠ k)
    (hab : a+b = 1) :
    (∑ w, -4*t^2*vdir i j k a b w*sN G (vdir i j k a b) w / (1+sN G x w)^3) =
       4*t^2*a*b/(1+sN G x i)^3 + 4*t^2*b*a/(1+sN G x k)^3 := by
  have nij := G.ne_of_adj hij
  have njk := G.ne_of_adj hjk
  have hki : ¬ G.Adj k i := fun h => hik h.symm
  have mass (w : V) : sN G (vdir i j k a b) w =
      (if i ∈ nb G w then a else 0) + (if j ∈ nb G w then -1 else 0) +
      (if k ∈ nb G w then b else 0) := by
    unfold sN vdir
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq']
  have si : sN G (vdir i j k a b) i = -b := by
    rw [mass]
    simp [mem_nb, hij, hne.symm, hik]
    linarith
  have sk : sN G (vdir i j k a b) k = -a := by
    rw [mass]
    simp [mem_nb, hjk.symm, hne, hki]
    linarith
  have sj : sN G (vdir i j k a b) j = 0 := by
    rw [mass]
    simp [mem_nb, hij.symm, hjk]
    linarith
  rw [VGainProof_pair _ hne]
  · rw [si, sk]
    simp only [vdir, ite_true, ite_eq_right nij, ite_eq_right hne, ite_eq_right hne.symm,
      ite_eq_right njk.symm]
    ring
  · intro w hwi hwk
    by_cases hwj : w = j
    · subst w
      rw [sj, mul_zero, zero_div]
    · simp [vdir, hwi, hwj, hwk]

theorem vt_gain : VGain.{u} := by
  intro V inst G x i j k a b t hx hij hjk hik hne ha hb hab ht hp hm
  obtain ⟨hpos, hu⟩ := VGainProof_drop hx hik hne
  have hl := VGainProof_second G hx hp hm
  rw [VGainProof_cross x t hij hjk hik hne hab] at hl
  refine ⟨hpos, (mul_lt_mul_of_pos_left hu (show 0 < 2*t^2*a*b by positivity)).trans_le ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (mul_pos (hx i) (hx k)).le)
  apply le_of_eq
  ring

-- A zero neighborhood increment is allowed, even with nonzero numerator shift.
example (d x h t : ℝ) (hd : 0 < d) (hp : 0 < x+t*h) (hm : 0 < x+(-t)*h) :
    0 ≤ (x+t*h)/d^2 + (x+(-t)*h)/d^2 - 2*(x/d^2) := by
  simpa using VGainProof_row (s := 0) hd (by simpa) (by simpa) hp hm

end DaviesKangOccupancy
