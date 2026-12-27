/-
Adapted from Cinna Davis & OpenAI Codex, DaviesKangOccupancy/Extremal.lean
(clique_dir_absurd and the second-difference argument), revision 7321bdbfad2d8114b73205d94ea99c337c31c0aa.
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

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u

/-- At fixed numerator the reciprocal square has positive midpoint excess. -/
private theorem VCliqueProof_strict {x u d : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hp : 0 < u + d) (hm : 0 < u - d) (hd : d ≠ 0) :
    0 < x / (u + d)^2 + x / (u - d)^2 - 2 * (x / u^2) := by
  have e : x / (u + d)^2 + x / (u - d)^2 - 2 * (x / u^2) =
      2 * x * d^2 * (2 * u^2 + (u + d) * (u - d)) /
        (u^2 * (u + d)^2 * (u - d)^2) := by
    field_simp
    ring
  rw [e]
  positivity

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {x h : V → ℝ}

private theorem VCliqueProof_bench (hx : ∀ v, 0 < x v) {t : ℝ} (ht : 0 < t)
    (hp : ∀ v, 0 < vshift x h t v) (hm : ∀ v, 0 < vshift x h (-t) v)
    (hterm : ∀ w, h w = 0 ∨ sN G h w = 0) (hex : ∃ w, h w = 0 ∧ sN G h w ≠ 0) :
    0 < vb G (vshift x h t) + vb G (vshift x h (-t)) - 2 * vb G x := by
  have strict (w : V) (hw : h w = 0) (hd : sN G h w ≠ 0) :
      0 < vshift x h t w / (1 + sN G (vshift x h t) w)^2 +
        vshift x h (-t) w / (1 + sN G (vshift x h (-t)) w)^2 -
        2 * (x w / (1 + sN G x w)^2) := by
    have hu := sN_nonneg (G := G) (fun v => (hx v).le) w
    have h1 := sN_nonneg (G := G) (x := vshift x h t) (fun v => (hp v).le) w
    have h2 := sN_nonneg (G := G) (x := vshift x h (-t)) (fun v => (hm v).le) w
    unfold vshift at h1 h2 ⊢
    rw [sN_lin] at h1 h2
    rw [sN_lin, sN_lin]
    rw [hw, mul_zero, mul_zero, add_zero, ← add_assoc, ← add_assoc, neg_mul, ← sub_eq_add_neg]
    exact VCliqueProof_strict (u := 1 + sN G x w) (d := t * sN G h w) (hx w)
      (by linarith only [hu]) (by linarith only [h1]) (by linarith only [h2])
      (mul_ne_zero ht.ne' hd)
  rw [vb, vb, vb, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_pos'
  · intro w _
    by_cases hd : sN G h w = 0
    · unfold vshift
      rw [sN_lin, sN_lin]
      simp only [hd, mul_zero, add_zero]
      exact le_of_eq (by ring)
    · exact (strict w ((hterm w).resolve_right hd) hd).le
  · obtain ⟨w, hw, hd⟩ := hex
    exact ⟨w, mem_univ w, strict w hw hd⟩

private theorem VCliqueProof_var (Q : Finset V) (hQ : IsCliqueF G Q)
    (hsupp : ∀ v, v ∉ Q → h v = 0) (hZ : ∑ v ∈ Q, h v * Zv G x v = 0) (t : ℝ) :
    var G (vshift x h t) + var G (vshift x h (-t)) ≤ 2 * var G x := by
  unfold vshift
  have hZt : ∀ s : ℝ, Z G (fun v => x v + s * h v) = Z G x := by
    intro s
    rw [Z, S_clique_perturb G x _ _ Q hQ (fun u hu => by simp [hsupp u hu]) (fun _ => True)]
    have : ∑ v ∈ Q, (x v + s * h v - x v) * S G x (fun J => Disjoint J (nb G v) ∧ True)
        (fun J => (fun _ => (1 : ℝ)) (insert v J)) = s * ∑ v ∈ Q, h v * Zv G x v := by
      rw [mul_sum]; apply sum_congr rfl; intro v _
      rw [Zv, S_congr (Q := fun J => Disjoint J (nb G v)) (g := fun _ => 1)
        (fun _ _ => by simp) (fun _ _ _ => rfl)]
      ring
    rw [this, hZ, mul_zero, add_zero]; rfl
  have mid (f : Finset V → ℝ) :
      S G (fun v => x v + t * h v) (fun _ => True) f / Z G x +
      S G (fun v => x v + (-t) * h v) (fun _ => True) f / Z G x =
      2 * (S G x (fun _ => True) f / Z G x) := by
    rw [← add_div, ← mul_div_assoc]
    congr 1
    rw [S_clique_perturb G x _ f Q hQ (fun u hu => by simp [hsupp u hu]) (fun _ => True),
        S_clique_perturb G x (fun v => x v + (-t) * h v) f Q hQ
          (fun u hu => by simp [hsupp u hu]) (fun _ => True)]
    rw [add_add_add_comm, ← sum_add_distrib, sum_eq_zero (fun v _ => by ring)]
    ring
  have sq (a b m : ℝ) (e : a + b = 2 * m) : 2 * m^2 ≤ a^2 + b^2 := by
    nlinarith only [sq_nonneg (a - b), congrArg (fun r : ℝ => r^2) e]
  simp only [var, hZt, Y, Y2]
  linarith only [mid (fun I => (I.card : ℝ)^2), sq _ _ _ (mid (fun I => (I.card : ℝ)))]

theorem vt_clique : VClique.{u} := by
  intro V inst G x T c hx hT hgood heq Q hQ h hsupp hsum hZ hbd hex
  have hsum' : ∑ v, h v = 0 := by
    rw [← hsum]; symm
    exact sum_subset (subset_univ Q) (fun v _ hv => hsupp v hv)
  obtain ⟨w, hw, hd⟩ := hex
  have : Nonempty V := ⟨w⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image univ x univ_nonempty
  let t := x m / 2
  have ht : 0 < t := half_pos (hx m)
  have small (v : V) : t < x v := lt_of_lt_of_le (half_lt_self (hx m)) (hm v (mem_univ v))
  have hp : ∀ v, 0 < vshift x h t v := by
    intro v
    unfold vshift
    nlinarith [small v, (abs_le.mp (hbd v)).1]
  have hn : ∀ v, 0 < vshift x h (-t) v := by
    intro v
    unfold vshift
    nlinarith [small v, (abs_le.mp (hbd v)).2]
  have budget (s : ℝ) : ∑ v, vshift x h s v ≤ T := by
    unfold vshift
    rw [sum_add_distrib, ← mul_sum, hsum', mul_zero, add_zero]
    exact hT
  have term (v : V) : h v = 0 ∨ sN G h v = 0 := by
    by_cases hv : v ∈ Q
    · right
      rw [sN, ← sum_subset (clique_subset_nb hQ hv) (fun u _ hu => hsupp u hu)]
      exact hsum
    · exact Or.inl (hsupp v hv)
  have hb := VCliqueProof_bench hx ht hp hn term ⟨w, hsupp w hw, hd⟩
  have hv := VCliqueProof_var Q hQ hsupp hZ t
  have p := hgood _ hp (budget t)
  have n := hgood _ hn (budget (-t))
  unfold vg at p n heq
  linarith only [p, n, heq, hb, hv]

-- Boundary: with zero neighborhood displacement both shifts cancel exactly.
example (x u r : ℝ) : (x + r) / u^2 + (x - r) / u^2 - 2 * (x / u^2) = 0 := by ring

end DaviesKangOccupancy
