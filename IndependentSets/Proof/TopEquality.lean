import IndependentSets.Proof.TopSizes
import Mathlib.Combinatorics.Hall.Basic

/-!
# Equality for the two largest sizes

If the inequality of Proposition 8 is an equality, then the graph is a union of cliques. The proof
follows the paper. A smallest counterexample has no adjacent twins and its edges are ordered by the
derivatives of the top coefficient, so it is bipartite. Hall's theorem then gives a partition into
edges and single vertices, one for each vertex of a largest independent set.

The section on twins, the direction lemmas and the estimate for the benchmark adapt fragments of
Extremal.lean and Perturb.lean of DaviesKangOccupancy by OpenAI Codex and Cinna Davis,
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
open DaviesKangOccupancy

noncomputable section
namespace TopSizes
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ} {k : ℕ}

/-! ### The coefficients and the benchmark -/

def phi (k : ℕ) : Finset V → ℝ := fun I => if I.card = k then 1 else 0

/-- Total weight of the independent sets of size `k`. -/
def lev (G : SimpleGraph V) (x : V → ℝ) (k : ℕ) : ℝ := S G x (fun _ => True) (phi k)

def tb (G : SimpleGraph V) (x : V → ℝ) : ℝ := ∑ v, x v / sN G x v ^ 2

def Cap (G : SimpleGraph V) (k : ℕ) : Prop := ∀ I, Indep G I → I.card ≤ k + 1

theorem phi_nonneg (k : ℕ) (I : Finset V) : 0 ≤ phi k I := by
  unfold phi; split_ifs <;> norm_num

theorem lev_eq (G : SimpleGraph V) (x : V → ℝ) (k : ℕ) : lev G x k = coeff G x k := by
  rw [lev, S_def, coeff, level, sets, filter_filter, sum_filter]
  apply sum_congr rfl
  intro I _
  by_cases h : Indep G I
  · have h' := (indep_iff_isIndepSet G I).1 h
    by_cases hk : I.card = k <;> simp [phi, h, h', hk]
  · have h' : ¬ G.IsIndepSet (I : Set V) := fun e => h ((indep_iff_isIndepSet G I).2 e)
    simp [h, h']

theorem closed_eq (G : SimpleGraph V) (x : V → ℝ) (v : V) : closed G x v = sN G x v := by
  have : nb G v = insert v (G.neighborFinset v) := by
    ext u; simp [mem_nb, SimpleGraph.mem_neighborFinset]
  rw [closed, sN, this, sum_insert (by simp)]

theorem sN_pos (hx : ∀ v, 0 < x v) (v : V) : 0 < sN G x v :=
  (hx v).trans_le (single_le_sum (fun u _ => (hx u).le) (self_mem_nb G v))

/-- The inequality, without division. -/
theorem low (hx : ∀ v, 0 < x v) (hc : Cap G k) : tb G x * lev G x (k + 1) ≤ lev G x k := by
  have h := top_cross (G := G) (w := x) (r := k + 1) (fun v => (hx v).le) k.succ_pos
    (fun I hI _ => hc I ((indep_iff_isIndepSet G I).2 (mem_filter.1 hI).2))
  simpa only [closed_eq, ← lev_eq, Nat.add_sub_cancel, tb] using h

theorem exists_top (hD : 0 < lev G x k) : ∃ I, Indep G I ∧ I.card = k := by
  by_contra h
  push Not at h
  apply hD.ne'
  rw [lev, S_def]
  apply sum_eq_zero
  intro I _
  by_cases hI : Indep G I
  · simp [phi, h I hI]
  · simp [hI]

/-! ### Convexity of the benchmark -/

private theorem strict_mid {x u d : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hp : 0 < u + d) (hm : 0 < u - d) (hd : d ≠ 0) :
    0 < x / (u + d)^2 + x / (u - d)^2 - 2 * (x / u^2) := by
  have e : x / (u + d)^2 + x / (u - d)^2 - 2 * (x / u^2) =
      2 * x * d^2 * (2 * u^2 + (u + d) * (u - d)) /
        (u^2 * (u + d)^2 * (u - d)^2) := by
    field_simp
    ring
  rw [e]
  positivity

theorem tb_clique {h : V → ℝ} (hx : ∀ v, 0 < x v) {t : ℝ} (ht : 0 < t)
    (hp : ∀ v, 0 < vshift x h t v) (hm : ∀ v, 0 < vshift x h (-t) v)
    (hterm : ∀ w, h w = 0 ∨ sN G h w = 0) (hex : ∃ w, h w = 0 ∧ sN G h w ≠ 0) :
    0 < tb G (vshift x h t) + tb G (vshift x h (-t)) - 2 * tb G x := by
  have strict (w : V) (hw : h w = 0) (hd : sN G h w ≠ 0) :
      0 < vshift x h t w / (sN G (vshift x h t) w)^2 +
        vshift x h (-t) w / (sN G (vshift x h (-t)) w)^2 -
        2 * (x w / (sN G x w)^2) := by
    have h1 := sN_pos (G := G) hp w
    have h2 := sN_pos (G := G) hm w
    unfold vshift at h1 h2 ⊢
    rw [sN_lin] at h1 h2
    rw [sN_lin, sN_lin]
    rw [hw, mul_zero, mul_zero, add_zero, neg_mul, ← sub_eq_add_neg]
    exact strict_mid (u := sN G x w) (d := t * sN G h w) (hx w) (sN_pos hx w)
      h1 (by linarith only [h2]) (mul_ne_zero ht.ne' hd)
  rw [tb, tb, tb, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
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

/-! ### Moving activity inside a clique -/

theorem shift_clique {h : V → ℝ} (Q : Finset V) (hQ : IsCliqueF G Q)
    (hsupp : ∀ v, v ∉ Q → h v = 0) (t : ℝ) (f : Finset V → ℝ) :
    S G (vshift x h t) (fun _ => True) f =
      S G x (fun _ => True) f + t * ∑ v ∈ Q, h v * Ev G x v f := by
  rw [S_clique_perturb G x _ f Q hQ (fun u hu => by simp [vshift, hsupp u hu]) (fun _ => True),
    mul_sum]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [Ev, S_congr (Q := fun J => Disjoint J (nb G v)) (g := fun J => f (insert v J))
    (fun _ _ => by simp) (fun _ _ _ => rfl)]
  simp only [vshift]
  ring

/-- Claim 2 for the top coefficients. -/
theorem no_clique (hx : ∀ v, 0 < x v) (hc : Cap G k) (hD : 0 < lev G x (k + 1))
    (heq : lev G x k = tb G x * lev G x (k + 1)) (Q : Finset V) (hQ : IsCliqueF G Q) (h : V → ℝ)
    (hsupp : ∀ v, v ∉ Q → h v = 0) (hsum : ∑ v ∈ Q, h v = 0)
    (hb : ∑ v ∈ Q, h v * Ev G x v (phi (k + 1)) = 0) (hbd : ∀ v, |h v| ≤ 1)
    (hex : ∃ w, w ∉ Q ∧ sN G h w ≠ 0) : False := by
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
  have term (v : V) : h v = 0 ∨ sN G h v = 0 := by
    by_cases hv : v ∈ Q
    · right
      rw [sN, ← sum_subset (clique_subset_nb hQ hv) (fun u _ hu => hsupp u hu)]
      exact hsum
    · exact Or.inl (hsupp v hv)
  have conv := mul_pos (tb_clique hx ht hp hn term ⟨w, hsupp w hw, hd⟩) hD
  have p := low hp hc
  have n := low hn hc
  have d1 : ∀ s, lev G (vshift x h s) (k + 1) = lev G x (k + 1) := by
    intro s
    rw [lev, shift_clique Q hQ hsupp, hb, mul_zero, add_zero, lev]
  have d2 : lev G (vshift x h t) k + lev G (vshift x h (-t)) k = 2 * lev G x k := by
    rw [lev, lev, shift_clique Q hQ hsupp, shift_clique Q hQ hsupp, lev]
    ring
  rw [d1] at p n
  linarith only [p, n, heq, d2, conv]

/-! ### Adding the missing edge of an induced path -/

private theorem rem {d y : ℝ} (hd : 0 < d) (hy : 0 < d+y) :
    1/(d+y)^2 - (1/d^2 - 2*y/d^3) =
      y^2 * (d + 2*(d+y)) / (d^3 * (d+y)^2) := by
  field_simp
  ring

private theorem tan {d y z : ℝ} (hd : 0 < d) (hy : 0 < d+y) (hz : 0 < z) :
    z * (1/d^2 - 2*y/d^3) ≤ z/(d+y)^2 := by
  rw [← mul_one_div z]
  apply mul_le_mul_of_nonneg_left _ hz.le
  apply sub_nonneg.mp
  rw [rem hd hy]
  positivity

private theorem row {d x h s t : ℝ} (hd : 0 < d)
    (hp : 0 < d+t*s) (hm : 0 < d+(-t)*s)
    (xp : 0 < x+t*h) (xm : 0 < x+(-t)*h) :
    -4*t^2*h*s / d^3 ≤ (x+t*h)/(d+t*s)^2 + (x+(-t)*h)/(d+(-t)*s)^2 - 2*(x/d^2) := by
  refine le_trans ?_ (sub_le_sub (add_le_add (tan hd hp xp) (tan hd hm xm)) le_rfl)
  apply le_of_eq
  ring

private theorem edge {d x y : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    0 < x/d^2 - x/(d+y)^2 ∧ x/d^2 - x/(d+y)^2 < 2*x*y/d^3 := by
  have hp := add_pos hd hy
  constructor
  · apply sub_pos.mpr
    exact div_lt_div_of_pos_left hx (by positivity) (by nlinarith)
  · have h : 1/d^2 - 2*y/d^3 < 1/(d+y)^2 := by
      apply sub_pos.mp
      rw [rem hd hp]
      positivity
    have hmul := mul_lt_mul_of_pos_left h hx
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]

private theorem pair (f : V → ℝ) {i k : V} (hne : i ≠ k)
    (ho : ∀ w, w ≠ i → w ≠ k → f w = 0) : ∑ w, f w = f i + f k := by
  have hk : k ∈ univ.erase i := mem_erase.2 ⟨hne.symm, mem_univ k⟩
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hk]
  have hz : ∑ w ∈ (univ.erase i).erase k, f w = 0 := by
    apply sum_eq_zero
    intro w hw
    simp only [mem_erase] at hw
    exact ho w hw.2.1 hw.1
  rw [hz, zero_add, add_comm]

private theorem second {h : V → ℝ} {t : ℝ}
    (hx : ∀ v, 0 < x v) (hp : ∀ v, 0 < vshift x h t v) (hm : ∀ v, 0 < vshift x h (-t) v) :
    (∑ w, -4*t^2*h w*sN G h w / (sN G x w)^3) ≤
      tb G (vshift x h t) + tb G (vshift x h (-t)) - 2*tb G x := by
  rw [tb, tb, tb, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro w _
  have p := sN_pos (G := G) hp w
  have m := sN_pos (G := G) hm w
  unfold vshift at p m ⊢
  rw [sN_lin] at p m
  rw [sN_lin, sN_lin]
  exact row (sN_pos hx w) p m (hp w) (hm w)

private theorem drop {i k : V}
    (hx : ∀ v, 0 < x v) (hik : ¬ G.Adj i k) (hne : i ≠ k) :
    0 < tb G x - tb (addEdge G i k) x ∧
    tb G x - tb (addEdge G i k) x <
      2*x i*x k/(sN G x i)^3 + 2*x k*x i/(sN G x k)^3 := by
  have hki : k ∉ nb G i := fun h => (mem_nb.mp h).elim hne.symm hik
  have hik2 : i ∉ nb G k := fun h => hki (mem_nb_comm.mp h)
  have si : sN (addEdge G i k) x i = sN G x i + x k := by
    rw [sN, nb_addEdge_i hne, sum_insert hki, sN, add_comm]
  have sk : sN (addEdge G i k) x k = sN G x k + x i := by
    rw [sN, nb_addEdge_k hne, sum_insert hik2, sN, add_comm]
  have hi := edge (sN_pos (G := G) hx i) (hx i) (hx k)
  have hk := edge (sN_pos (G := G) hx k) (hx k) (hx i)
  unfold tb
  rw [← sum_sub_distrib, pair _ hne, si, sk]
  · exact ⟨add_pos hi.1 hk.1, add_lt_add hi.2 hk.2⟩
  · intro w hwi hwk
    simp only [sN, nb_addEdge_other hwi hwk, sub_self]

private theorem cross (x : V → ℝ) {i j k : V} {a b : ℝ} (t : ℝ)
    (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k) (hne : i ≠ k)
    (hab : a+b = 1) :
    (∑ w, -4*t^2*vdir i j k a b w*sN G (vdir i j k a b) w / (sN G x w)^3) =
       4*t^2*a*b/(sN G x i)^3 + 4*t^2*b*a/(sN G x k)^3 := by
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
  rw [pair _ hne]
  · rw [si, sk]
    simp only [vdir, ite_true, ite_eq_right nij, ite_eq_right hne, ite_eq_right hne.symm,
      ite_eq_right njk.symm]
    ring
  · intro w hwi hwk
    by_cases hwj : w = j
    · subst w
      rw [sj, mul_zero, zero_div]
    · simp [vdir, hwi, hwj, hwk]

private theorem gain {i j k : V} {a b t : ℝ}
    (hx : ∀ v, 0 < x v) (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k) (hne : i ≠ k)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (ht : 0 < t)
    (hp : ∀ v, 0 < vshift x (vdir i j k a b) t v)
    (hm : ∀ v, 0 < vshift x (vdir i j k a b) (-t) v) :
    0 < tb G x - tb (addEdge G i k) x ∧
    2 * t^2 * a * b * (tb G x - tb (addEdge G i k) x) <
      x i * x k * (tb G (vshift x (vdir i j k a b) t) +
        tb G (vshift x (vdir i j k a b) (-t)) - 2 * tb G x) := by
  obtain ⟨hpos, hu⟩ := drop hx hik hne
  have hl := second (G := G) hx hp hm
  rw [cross x t hij hjk hik hne hab] at hl
  refine ⟨hpos, (mul_lt_mul_of_pos_left hu (show 0 < 2*t^2*a*b by positivity)).trans_le ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (mul_pos (hx i) (hx k)).le)
  apply le_of_eq
  ring

private theorem expand (x : V → ℝ)
    {i j k : V} (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k)
    (hne : i ≠ k) (a b t : ℝ) (f : Finset V → ℝ) :
    S G (vshift x (vdir i j k a b) t) (fun _ => True) f =
    S G x (fun _ => True) f +
      t * (a * Ev G x i f - Ev G x j f + b * Ev G x k f) +
      t^2 * a * b * Eik G x i k f := by
  rw [S_path_perturb G x _ f hij hjk hik hne
    (fun u hi hj hk => by simp [vshift, vdir, hi, hj, hk])]
  have h₁ := G.ne_of_adj hij
  have h₂ := G.ne_of_adj hjk
  simp [vshift, vdir, h₁, h₁.symm, h₂, h₂.symm, hne, hne.symm]
  ring

private theorem step (hx : ∀ v, 0 < x v) {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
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

theorem cap_addEdge {i j : V} (hne : i ≠ j) (hc : Cap G k) : Cap (addEdge G i j) k :=
  fun I hI => hc I ((indep_addEdge hne I).1 hI).1

/-- Claim 4 for the top coefficients, on an induced path. -/
theorem no_path (hx : ∀ v, 0 < x v) (hc : Cap G k) (hD : 0 < lev G x (k + 1))
    (heq : lev G x k = tb G x * lev G x (k + 1)) {i j l : V} (hij : G.Adj i j) (hjl : G.Adj j l)
    (hil : ¬ G.Adj i l) (hne : i ≠ l) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hv : a * Ev G x i (phi (k + 1)) - Ev G x j (phi (k + 1)) + b * Ev G x l (phi (k + 1)) = 0) :
    False := by
  obtain ⟨t, ht, hp, hm⟩ := step hx (G.ne_of_adj hij) (G.ne_of_adj hjl) hne ha hb hab
  obtain ⟨hL, hg⟩ := gain hx hij hjl hil hne ha hb hab ht hp hm
  have p := low hp hc
  have n := low hm hc
  have e := low (G := addEdge G i l) hx (cap_addEdge hne hc)
  have hE : 0 ≤ Eik G x i l (phi (k + 1)) :=
    S_nonneg (fun v => (hx v).le) (fun _ _ _ => phi_nonneg _ _)
  have d1 : ∀ s, lev G (vshift x (vdir i j l a b) s) (k + 1) =
      lev G x (k + 1) + s^2 * a * b * Eik G x i l (phi (k + 1)) := by
    intro s
    rw [lev, expand x hij hjl hil hne, hv, mul_zero, add_zero, lev]
  have d2 : lev G (vshift x (vdir i j l a b) t) k + lev G (vshift x (vdir i j l a b) (-t)) k =
      2 * lev G x k + 2 * (t^2 * a * b * Eik G x i l (phi k)) := by
    rw [lev, lev, expand x hij hjl hil hne, expand x hij hjl hil hne, lev]
    ring
  have d3 : ∀ m, lev (addEdge G i l) x m = lev G x m - x i * x l * Eik G x i l (phi m) := by
    intro m
    rw [lev, S_addEdge G x _ hil hne, lev]
  rw [d1] at p n
  rw [neg_sq] at n
  rw [d3, d3] at e
  have hP : 0 < x i * x l := mul_pos (hx i) (hx l)
  have hs : 0 < t^2 * a * b := by positivity
  generalize Eik G x i l (phi (k + 1)) = E at *
  generalize Eik G x i l (phi k) = E' at *
  generalize lev G x (k + 1) = D at *
  generalize lev G x k = A at *
  generalize lev G (vshift x (vdir i j l a b) t) k = A₁ at *
  generalize lev G (vshift x (vdir i j l a b) (-t)) k = A₂ at *
  generalize tb G (vshift x (vdir i j l a b) t) = B₁ at *
  generalize tb G (vshift x (vdir i j l a b) (-t)) = B₂ at *
  generalize tb (addEdge G i l) x = C at *
  generalize tb G x = B at *
  generalize x i * x l = P at *
  have hg' : 2 * (t^2 * a * b) * (B - C) < P * (B₁ + B₂ - 2 * B) := by linarith only [hg]
  generalize t^2 * a * b = s at *
  subst heq
  have hDE : 0 < D + s * E := add_pos_of_pos_of_nonneg hD (mul_nonneg hs.le hE)
  have h1 := mul_lt_mul_of_pos_right hg' hDE
  have h2 := mul_le_mul_of_nonneg_left (add_le_add p n) hP.le
  have h3 := mul_le_mul_of_nonneg_left e (mul_nonneg zero_le_two hs.le)
  have h4 := mul_nonneg (mul_nonneg hL.le hE) (mul_nonneg hs.le (add_pos hs hP).le)
  rw [d2] at h2
  linarith only [h1, h2, h3, h4]

/-! ### The ordering -/

private theorem sN_vdir (G : SimpleGraph V) (i j k : V) (a c : ℝ) (w : V) :
    sN G (vdir i j k a c) w =
      (if i ∈ nb G w then a else 0) + (if j ∈ nb G w then -1 else 0) +
        (if k ∈ nb G w then c else 0) := by
  simp [sN, vdir, sum_add_distrib]

private theorem distinguish {i j : V} (hij : G.Adj i j) (hne : nb G i ≠ nb G j) :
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

set_option maxHeartbeats 1200000 in
theorem ordered (hx : ∀ v, 0 < x v) (hc : Cap G k) (hD : 0 < lev G x (k + 1))
    (heq : lev G x k = tb G x * lev G x (k + 1))
    (htw : ∀ i j, G.Adj i j → nb G i ≠ nb G j) :
    (∀ i j, G.Adj i j → Ev G x i (phi (k + 1)) ≠ Ev G x j (phi (k + 1))) ∧
    (∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → Ev G x i (phi (k + 1)) < Ev G x j (phi (k + 1)) →
      Ev G x j (phi (k + 1)) < Ev G x l (phi (k + 1)) → False) := by
  constructor
  · intro i j hij he
    have hne : i ≠ j := G.ne_of_adj hij
    obtain ⟨w, hwi, hwj, hw⟩ := distinguish hij (htw i j hij)
    refine no_clique hx hc hD heq {i, j} ?_ (vdir i j j 1 0) ?_ ?_ ?_ ?_ ?_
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
    · rw [sum_pair hne]; simp [vdir, hne, hne.symm, he]
    · intro v; simp only [vdir]; split_ifs <;> norm_num
    · refine ⟨w, by simp [hwi, hwj], ?_⟩
      rw [sN_vdir]
      by_cases hi : i ∈ nb G w <;> by_cases hj : j ∈ nb G w <;> simp_all
  · intro i j l hij hjl hil' h1 h2
    have hne_ij : i ≠ j := G.ne_of_adj hij
    have hne_jl : j ≠ l := G.ne_of_adj hjl
    set ai := Ev G x i (phi (k + 1)) with hai
    set aj := Ev G x j (phi (k + 1)) with haj
    set al := Ev G x l (phi (k + 1)) with hal
    have hd : 0 < al - ai := by linarith
    set hi := (al - aj) / (al - ai) with hhi
    set hk := (aj - ai) / (al - ai) with hhk
    have hi0 : 0 < hi := div_pos (by linarith) hd
    have hk0 : 0 < hk := div_pos (by linarith) hd
    have hs : hi + hk = 1 := by rw [hhi, hhk]; field_simp; ring
    have hvac : hi * ai - aj + hk * al = 0 := by rw [hhi, hhk]; field_simp; ring
    have vi : vdir i j l hi hk i = hi := by simp [vdir, hne_ij, hil']
    have vj : vdir i j l hi hk j = -1 := by simp [vdir, hne_ij.symm, hne_jl]
    have vl : vdir i j l hi hk l = hk := by simp [vdir, hil'.symm, hne_jl.symm]
    have off : ∀ v, v ≠ i → v ≠ j → v ≠ l → vdir i j l hi hk v = 0 := by
      intro v a b c; simp [vdir, a, b, c]
    by_cases hil : G.Adj i l
    · obtain ⟨w, hwi, hwj, hw⟩ := distinguish hij (htw i j hij)
      have hwl : w ≠ l := by
        rintro rfl
        exact hw ⟨fun _ => mem_nb.2 (Or.inr hjl.symm), fun _ => mem_nb.2 (Or.inr hil.symm)⟩
      have hiQ : i ∉ ({j, l} : Finset V) := by simp [hne_ij, hil']
      refine no_clique hx hc hD heq {i, j, l} ?_ (vdir i j l hi hk) ?_ ?_ ?_ ?_ ?_
      · intro u hu v hv huv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact (huv rfl).elim | assumption | exact G.adj_symm ‹_›
      · intro v hv
        simp only [mem_insert, mem_singleton, not_or] at hv
        exact off v hv.1 hv.2.1 hv.2.2
      · rw [sum_insert hiQ, sum_pair hne_jl, vi, vj, vl]; linarith
      · rw [sum_insert hiQ, sum_pair hne_jl, vi, vj, vl, ← hai, ← haj, ← hal]
        linear_combination hvac
      · intro v
        by_cases hvi : v = i
        · rw [hvi, vi, abs_of_pos hi0]; linarith
        by_cases hvj : v = j
        · rw [hvj, vj]; norm_num
        by_cases hvl : v = l
        · rw [hvl, vl, abs_of_pos hk0]; linarith
        rw [off v hvi hvj hvl]; simp
      · refine ⟨w, by simp [hwi, hwj, hwl], ?_⟩
        rw [sN_vdir]
        by_cases a : i ∈ nb G w <;> by_cases b : j ∈ nb G w <;> by_cases c' : l ∈ nb G w <;>
          simp only [a, b, c', ite_true, ite_false] <;> first
            | (exfalso; exact hw ⟨fun _ => b, fun _ => a⟩)
            | (exfalso; exact hw ⟨fun h => (a h).elim, fun h => (b h).elim⟩)
            | (intro h0; linarith)
    · exact no_path hx hc hD heq hij hjl hil hil' hi0 hk0 hs hvac

/-- An ordering of the edges without increasing paths gives a bipartition. -/
theorem bipartition (e : V → ℝ) (hE : ∀ i j, G.Adj i j → e i ≠ e j)
    (hB : ∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → e i < e j → e j < e l → False) :
    ∃ U : Finset V, ∀ i j, G.Adj i j → (i ∈ U ↔ j ∉ U) := by
  refine ⟨univ.filter (fun i => ∀ j, G.Adj i j → e j < e i), fun i j hij => ?_⟩
  constructor
  · intro hi hj
    exact lt_asymm ((mem_filter.1 hi).2 j hij) ((mem_filter.1 hj).2 i hij.symm)
  · intro hj
    rw [mem_filter] at hj ⊢
    push Not at hj
    obtain ⟨l, hjl, hl⟩ := hj (mem_univ j)
    have hl' : e j < e l := lt_of_le_of_ne hl (hE j l hjl)
    have hji : e j < e i := by
      rcases lt_or_gt_of_ne (hE i j hij) with h | h
      · exfalso
        refine hB i j l hij hjl ?_ h hl'
        rintro rfl; linarith
      · exact h
    refine ⟨mem_univ i, fun m him => ?_⟩
    rcases lt_or_gt_of_ne (hE i m him) with h | h
    · exfalso
      refine hB j i m hij.symm him ?_ hji h
      rintro rfl; linarith
    · exact h

/-! ### Blocks from Hall's theorem -/

theorem hall_side {I₀ : Finset V} (h0 : Indep G I₀)
    (hmax : ∀ I, Indep G I → I.card ≤ I₀.card) (P : V → Prop)
    (hP : ∀ u v, P u → P v → ¬ G.Adj u v) :
    ∃ f : V → V, (∀ v, v ∉ I₀ → P v → f v ∈ I₀ ∧ G.Adj v (f v)) ∧
      ∀ v w, v ∉ I₀ → P v → w ∉ I₀ → P w → f v = f w → v = w := by
  let t : {v : V // v ∉ I₀ ∧ P v} → Finset V := fun v => I₀.filter (fun u => G.Adj v.1 u)
  have hall : ∀ s : Finset {v : V // v ∉ I₀ ∧ P v}, s.card ≤ (s.biUnion t).card := by
    intro s
    let T : Finset V := s.map (Function.Embedding.subtype _)
    have hT : ∀ v ∈ T, v ∉ I₀ ∧ P v := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := mem_map.1 hv
      exact w.2
    have hN : s.biUnion t ⊆ I₀ := by
      intro u hu
      obtain ⟨w, _, hw⟩ := mem_biUnion.1 hu
      exact (mem_filter.1 hw).1
    have hcr : ∀ a ∈ I₀ \ s.biUnion t, ∀ b ∈ T, ¬ G.Adj b a := by
      intro a ha b hb hab
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hb
      obtain ⟨ha0, ha1⟩ := mem_sdiff.1 ha
      exact ha1 (mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨ha0, hab⟩⟩)
    have hJ : Indep G ((I₀ \ s.biUnion t) ∪ T) := by
      intro a ha b hb hab
      rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
      · exact h0 a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1 hab
      · exact hcr a ha b hb hab.symm
      · exact hcr b hb a ha hab
      · exact hP a b (hT a ha).2 (hT b hb).2 hab
    have hd : Disjoint (I₀ \ s.biUnion t) T := by
      rw [disjoint_left]
      intro a ha hb
      exact (hT a hb).1 (mem_sdiff.1 ha).1
    have h := hmax _ hJ
    rw [card_union_of_disjoint hd, card_sdiff_of_subset hN, card_map] at h
    have := card_le_card hN
    omega
  obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨fun v => if h : v ∉ I₀ ∧ P v then g ⟨v, h⟩ else v, ?_, ?_⟩
  · intro v h1 h2
    have h : v ∉ I₀ ∧ P v := ⟨h1, h2⟩
    simp only [dite_eq_left h]
    exact mem_filter.1 (hgt ⟨v, h⟩)
  · intro v w a b c d e
    simp only [dite_eq_left (show v ∉ I₀ ∧ P v from ⟨a, b⟩),
      dite_eq_left (show w ∉ I₀ ∧ P w from ⟨c, d⟩)] at e
    exact congrArg Subtype.val (hg e)

/-- A projection onto a largest independent set of a bipartite graph whose fibers are cliques. -/
theorem blocks {I₀ : Finset V} (h0 : Indep G I₀) (hmax : ∀ I, Indep G I → I.card ≤ I₀.card)
    {U : Finset V} (hU : ∀ i j, G.Adj i j → (i ∈ U ↔ j ∉ U)) :
    ∃ π : V → V, (∀ v, π v ∈ I₀) ∧ (∀ v ∈ I₀, π v = v) ∧
      ∀ v w, π v = π w → v ≠ w → G.Adj v w := by
  obtain ⟨f, hf, hf'⟩ := hall_side h0 hmax (fun v => v ∈ U)
    (fun u v hu hv h => ((hU u v h).1 hu) hv)
  obtain ⟨g, hg, hg'⟩ := hall_side h0 hmax (fun v => v ∉ U)
    (fun u v hu hv h => hu ((hU u v h).2 hv))
  let π : V → V := fun v => if v ∈ I₀ then v else if v ∈ U then f v else g v
  have in0 : ∀ v, v ∈ I₀ → π v = v := fun v h => ite_eq_left h
  have inU : ∀ v, v ∉ I₀ → v ∈ U → π v = f v := fun v h h' => by
    simp only [π, ite_eq_right h, ite_eq_left h']
  have inW : ∀ v, v ∉ I₀ → v ∉ U → π v = g v := fun v h h' => by
    simp only [π, ite_eq_right h, ite_eq_right h']
  refine ⟨π, ?_, in0, ?_⟩
  · intro v
    by_cases h : v ∈ I₀
    · rw [in0 v h]; exact h
    · by_cases h' : v ∈ U
      · rw [inU v h h']; exact (hf v h h').1
      · rw [inW v h h']; exact (hg v h h').1
  · have key : ∀ v w, v ∈ I₀ → π v = π w → v ≠ w → G.Adj v w := by
      intro v w hv e hne
      rw [in0 v hv] at e
      by_cases hw : w ∈ I₀
      · rw [in0 w hw] at e; exact (hne e).elim
      · by_cases hw' : w ∈ U
        · rw [inU w hw hw'] at e; rw [e]; exact (hf w hw hw').2.symm
        · rw [inW w hw hw'] at e; rw [e]; exact (hg w hw hw').2.symm
    have opp : ∀ a b, a ∉ I₀ → a ∈ U → b ∉ I₀ → b ∉ U → π a = π b → False := by
      intro a b ha ha' hb hb' e
      rw [inU a ha ha', inW b hb hb'] at e
      have h1 : f a ∉ U := (hU a (f a) (hf a ha ha').2).1 ha'
      have h2 : g b ∈ U := by
        by_contra h
        exact hb' ((hU b (g b) (hg b hb hb').2).2 h)
      rw [e] at h1
      exact h1 h2
    intro v w e hne
    by_cases hv : v ∈ I₀
    · exact key v w hv e hne
    by_cases hw : w ∈ I₀
    · exact (key w v hw e.symm hne.symm).symm
    by_cases hv' : v ∈ U <;> by_cases hw' : w ∈ U
    · rw [inU v hv hv', inU w hw hw'] at e; exact (hne (hf' v w hv hv' hw hw' e)).elim
    · exact (opp v w hv hv' hw hw' e).elim
    · exact (opp w v hw hw' hv hv' e.symm).elim
    · rw [inW v hv hv', inW w hw hw'] at e; exact (hne (hg' v w hv hv' hw hw' e)).elim

/-- Deleting the vertex in each block bounds the second coefficient. -/
theorem block_bound (hx : ∀ v, 0 < x v) {I₀ : Finset V} (hcard : I₀.card = k + 1) {π : V → V}
    (hπ0 : ∀ v, π v ∈ I₀) (hid : ∀ v ∈ I₀, π v = v)
    (hπ : ∀ v w, π v = π w → v ≠ w → G.Adj v w) :
    ∑ u ∈ I₀, lev G x (k + 1) / (∑ v ∈ univ.filter (fun v => π v = u), x v) ≤ lev G x k := by
  let F : V → ℝ := fun u => S G x (fun J => ∀ v ∈ J, π v ≠ u) (phi k)
  have inj : ∀ I, Indep G I → Set.InjOn π (I : Set V) := by
    intro I hI a ha b hb e
    by_contra hne
    exact hI a ha b hb (hπ a b e hne)
  have count : ∀ I, Indep G I → I.card = k →
      (I₀.filter (fun u => ∀ v ∈ I, π v ≠ u)).card = 1 := by
    intro I hI hk
    have e : I₀.filter (fun u => ∀ v ∈ I, π v ≠ u) = I₀ \ I.image π := by
      ext u; simp
    have hs : I.image π ⊆ I₀ := by
      intro a ha
      obtain ⟨v, _, rfl⟩ := mem_image.1 ha
      exact hπ0 v
    rw [e, card_sdiff_of_subset hs, card_image_of_injOn (inj I hI), hcard, hk]
    omega
  have hF : ∑ u ∈ I₀, F u = lev G x k := by
    simp only [F, lev, S_def]
    rw [sum_comm]
    apply sum_congr rfl
    intro I _
    by_cases hI : Indep G I
    · by_cases hk : I.card = k
      · simp only [hI, true_and, and_true, ite_true]
        rw [← sum_filter, sum_const, count I hI hk, one_smul]
      · simp [phi, hk]
    · simp [hI]
  have hD : ∀ u ∈ I₀, lev G x (k + 1) ≤ (∑ v ∈ univ.filter (fun v => π v = u), x v) * F u := by
    intro u hu
    have hQ : IsCliqueF G (univ.filter (fun v => π v = u)) := fun a ha b hb hab =>
      hπ a b ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) hab
    rw [lev, S_clique_decomp G x _ _ hQ (fun _ => True)]
    have z : S G x (fun I => True ∧ Disjoint I (univ.filter (fun v => π v = u)))
        (phi (k + 1)) = 0 := by
      rw [S_def]
      apply sum_eq_zero
      intro I _
      by_cases h : Indep G I ∧ (True ∧ Disjoint I (univ.filter (fun v => π v = u)))
      · have hne : I.card ≠ k + 1 := by
          intro hc
          have hs : I.image π ⊆ I₀.erase u := by
            intro a ha
            obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
            exact mem_erase.2 ⟨fun e => disjoint_left.1 h.2.2 hv
              (mem_filter.2 ⟨mem_univ v, e⟩), hπ0 v⟩
          have := card_le_card hs
          rw [card_image_of_injOn (inj I h.1), card_erase_of_mem hu] at this
          omega
        simp [phi, hne]
      · rw [ite_eq_right h]
    rw [z, zero_add, sum_mul]
    apply sum_le_sum
    intro v hv
    apply mul_le_mul_of_nonneg_left _ (hx v).le
    simp only [F, S_def]
    apply sum_le_sum
    intro J _
    by_cases h : Indep G J ∧ (Disjoint J (nb G v) ∧ True)
    · have h' : Indep G J ∧ ∀ w ∈ J, π w ≠ u := ⟨h.1, fun w hw e =>
        disjoint_left.1 h.2.1 hw (clique_subset_nb hQ hv (mem_filter.2 ⟨mem_univ w, e⟩))⟩
      rw [ite_eq_left h, ite_eq_left h']
      have hn : v ∉ J := fun hv' => disjoint_left.1 h.2.1 hv' (self_mem_nb G v)
      apply le_of_eq
      simp [phi, card_insert_of_notMem hn]
    · rw [ite_eq_right h]
      split_ifs
      · exact mul_nonneg (wt_nonneg (fun v => (hx v).le) J) (phi_nonneg _ _)
      · exact le_rfl
  rw [← hF]
  apply sum_le_sum
  intro u hu
  have hX : 0 < ∑ v ∈ univ.filter (fun v => π v = u), x v :=
    sum_pos (fun v _ => hx v) ⟨u, mem_filter.2 ⟨mem_univ u, hid u hu⟩⟩
  rw [div_le_iff₀ hX, mul_comm]
  exact hD u hu

/-- The ordered case of the equality statement. -/
theorem finish (hx : ∀ v, 0 < x v) (hc : Cap G k) (hD : 0 < lev G x (k + 1))
    (heq : lev G x k = tb G x * lev G x (k + 1))
    {U : Finset V} (hU : ∀ i j, G.Adj i j → (i ∈ U ↔ j ∉ U)) : Cluster G := by
  obtain ⟨I₀, h0, hcard⟩ := exists_top hD
  obtain ⟨π, hπ0, hid, hπ⟩ := blocks h0 (fun I hI => hcard ▸ hc I hI) hU
  by_contra hnc
  have he : ∃ v w, G.Adj v w ∧ π v ≠ π w := by
    by_contra h
    push Not at h
    exact hnc (fun a b c hab hbc hac => hπ a c ((h a b hab).trans (h b c hbc)) hac)
  let X : V → ℝ := fun u => ∑ v ∈ univ.filter (fun v => π v = u), x v
  have hX : ∀ v, 0 < X (π v) := fun v =>
    sum_pos (fun v _ => hx v) ⟨v, mem_filter.2 ⟨mem_univ v, rfl⟩⟩
  have hsub : ∀ v, univ.filter (fun w => π w = π v) ⊆ nb G v := by
    intro v w hw
    rw [mem_nb]
    by_cases h : w = v
    · exact Or.inl h
    · exact Or.inr (hπ v w (mem_filter.1 hw).2.symm (Ne.symm h))
  have hs : ∀ v, X (π v) ≤ sN G x v := fun v =>
    sum_le_sum_of_subset_of_nonneg (hsub v) (fun w _ _ => (hx w).le)
  have lt : tb G x < ∑ v, x v / X (π v) ^ 2 := by
    apply sum_lt_sum
    · intro v _
      exact div_le_div_of_nonneg_left (hx v).le (pow_pos (hX v) 2)
        (pow_le_pow_left₀ (hX v).le (hs v) 2)
    · obtain ⟨v, w, hvw, hne⟩ := he
      have st : X (π v) < sN G x v :=
        sum_lt_sum_of_subset (hsub v) (i := w) (mem_nb.2 (Or.inr hvw))
          (fun h => hne (mem_filter.1 h).2.symm) (hx w) (fun u _ _ => (hx u).le)
      exact ⟨v, mem_univ v, div_lt_div_of_pos_left (hx v) (pow_pos (hX v) 2)
        (pow_lt_pow_left₀ st (hX v).le two_ne_zero)⟩
  have e : ∑ v, x v / X (π v) ^ 2 = ∑ u ∈ I₀, 1 / X u := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := I₀) (g := π) (fun v _ => hπ0 v)]
    apply sum_congr rfl
    intro u hu
    have e1 : ∑ v ∈ univ.filter (fun v => π v = u), x v / X (π v) ^ 2 =
        ∑ v ∈ univ.filter (fun v => π v = u), x v / X u ^ 2 :=
      sum_congr rfl (fun v hv => by rw [(mem_filter.1 hv).2])
    rw [e1, ← sum_div]
    change X u / X u ^ 2 = 1 / X u
    have : X u ≠ 0 := by
      have := hX u
      rw [hid u hu] at this
      exact this.ne'
    field_simp
  have hb := block_bound (G := G) hx hcard hπ0 hid hπ
  have e2 : ∑ u ∈ I₀, lev G x (k + 1) / (∑ v ∈ univ.filter (fun v => π v = u), x v) =
      (∑ u ∈ I₀, 1 / X u) * lev G x (k + 1) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro u _
    change lev G x (k + 1) / X u = 1 / X u * lev G x (k + 1)
    ring
  rw [e2, ← e, heq] at hb
  exact (not_le_of_gt (mul_lt_mul_of_pos_right lt hD)) hb

/-! ### Twins -/

section twins
variable {i j : V}

private def tw (i j : V) (u : V) : V := if u = j then i else u

omit [Fintype V] in
private theorem tw_ne (hij : i ≠ j) (u : V) : tw i j u ≠ j := by
  unfold tw; split_ifs with h
  · exact hij
  · exact h

private theorem twin_adj (hnb : nb G i = nb G j) {b : V} (hbi : b ≠ i) (hbj : b ≠ j) :
    G.Adj j b ↔ G.Adj i b := by
  have := congrArg (fun s => b ∈ s) hnb
  simp only [mem_nb, eq_iff_iff, hbi, hbj, false_or] at this
  exact this.symm

private theorem tw_adj (hnb : nb G i = nb G j) {a b : V} (hab : tw i j a ≠ tw i j b) :
    G.Adj a b ↔ G.Adj (tw i j a) (tw i j b) := by
  unfold tw at hab ⊢
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp only [ha, hb, ite_true, ite_false] at hab ⊢
  · exact (hab rfl).elim
  · subst ha; exact twin_adj hnb (Ne.symm hab) hb
  · subst hb
    rw [G.adj_comm, twin_adj hnb hab ha, G.adj_comm]

private theorem cluster_of_twin (hij : G.Adj i j) (hnb : nb G i = nb G j)
    (hC : Cluster (G.comap (Function.Embedding.subtype (fun v => v ≠ j)))) : Cluster G := by
  have hne : i ≠ j := G.ne_of_adj hij
  have key : ∀ {b}, b ≠ i → b ≠ j → (G.Adj j b ↔ G.Adj i b) :=
    fun hbi hbj => twin_adj hnb hbi hbj
  intro u v w huv hvw huw
  have pr : ∀ a b, tw i j a = tw i j b → a ≠ b → (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    intro a b h hab
    unfold tw at h
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp only [ha, hb, ite_true, ite_false] at h
    · exact (hab (ha.trans hb.symm)).elim
    · exact Or.inr ⟨ha, h.symm⟩
    · exact Or.inl ⟨h, hb⟩
    · exact (hab h).elim
  by_cases h1 : tw i j u = tw i j w
  · rcases pr u w h1 huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hij
    · exact hij.symm
  by_cases h2 : tw i j u = tw i j v
  · have hwu : w ≠ u := Ne.symm huw
    have hwv : w ≠ v := (G.ne_of_adj hvw).symm
    rcases pr u v h2 (G.ne_of_adj huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (key hwu hwv).1 hvw
    · exact (key hwv hwu).2 hvw
  by_cases h3 : tw i j v = tw i j w
  · have hu1 : u ≠ v := G.ne_of_adj huv
    rcases pr v w h3 (G.ne_of_adj hvw) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [G.adj_comm] at huv ⊢; exact (key hu1 huw).2 huv
    · rw [G.adj_comm] at huv ⊢; exact (key huw hu1).1 huv
  have a1 := (tw_adj hnb h2).1 huv
  have a2 := (tw_adj hnb h3).1 hvw
  have := hC ⟨tw i j u, tw_ne hne u⟩ ⟨tw i j v, tw_ne hne v⟩ ⟨tw i j w, tw_ne hne w⟩ a1 a2
    (fun h => h1 (congrArg Subtype.val h))
  exact (tw_adj hnb h1).2 this

end twins

theorem tb_twin (G : SimpleGraph V) (x : V → ℝ) {i j : V} (hij : G.Adj i j)
    (hnb : nb G i = nb G j)
    (key : ∀ v, Function.update (Function.update x i (x i + x j)) j 0 v =
      x v + (if v = i then x j else 0) - (if v = j then x j else 0)) :
    tb G (Function.update (Function.update x i (x i + x j)) j 0) = tb G x := by
  have hne : i ≠ j := G.ne_of_adj hij
  rw [tb, tb]
  simp_rw [sN_twin G x hij hnb]
  have hs : sN G x i = sN G x j := by rw [sN, sN, hnb]
  have key2 : ∀ w, Function.update (Function.update x i (x i + x j)) j 0 w / (sN G x w) ^ 2 =
      x w / (sN G x w) ^ 2 + (if w = i then x j / (sN G x i) ^ 2 else 0) -
        (if w = j then x j / (sN G x j) ^ 2 else 0) := by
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

theorem tb_transport {W : Type u} [Fintype W] (G : SimpleGraph V) (f : W ↪ V) (x : V → ℝ)
    (h0 : ∀ v, v ∉ Set.range f → x v = 0) : tb G x = tb (G.comap f) (x ∘ f) := by
  rw [tb, tb]
  have : ∑ v, x v / sN G x v ^ 2 = ∑ v ∈ univ.map f, x v / sN G x v ^ 2 := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv
    rw [h0 v (fun ⟨w, hw⟩ => hv (hw ▸ mem_map_of_mem _ (mem_univ w))), zero_div]
  rw [this, sum_map]
  apply sum_congr rfl
  intro w _
  rw [sN_transport G f x h0 w]
  rfl

/-! ### The induction -/

/-- Equality forces every component to be complete. -/
theorem rigid (k : ℕ) : ∀ (n : ℕ) (V : Type u) [Fintype V], Fintype.card V = n →
    ∀ (G : SimpleGraph V) (x : V → ℝ), (∀ v, 0 < x v) → Cap G k → 0 < lev G x (k + 1) →
      lev G x k = tb G x * lev G x (k + 1) → Cluster G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ hn G x hx hc hD heq
  have htw : ∀ i j, G.Adj i j → nb G i = nb G j → Cluster G := by
    intro i j hij hnb
    have hne : i ≠ j := G.ne_of_adj hij
    apply cluster_of_twin hij hnb
    set x' := Function.update (Function.update x i (x i + x j)) j 0 with hx'
    set f := Function.Embedding.subtype (fun v : V => v ≠ j) with hf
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
    have hl : ∀ m, lev (G.comap f) (x' ∘ f) m = lev G x m := by
      intro m
      have h1 := S_card_transport G f x' hxr (fun n => if n = m then (1 : ℝ) else 0)
      have h2 := S_twin G x hij hnb (fun n => if n = m then (1 : ℝ) else 0)
      exact h1.symm.trans h2
    have hb : tb (G.comap f) (x' ∘ f) = tb G x :=
      (tb_transport G f x' hxr).symm.trans (tb_twin G x hij hnb hval)
    refine ih (Fintype.card {v // v ≠ j}) ?_ {v // v ≠ j} rfl (G.comap f) (x' ∘ f) ?_ ?_ ?_ ?_
    · rw [← hn]
      exact Fintype.card_subtype_lt (p := fun v => v ≠ j) (x := j) (by simp)
    · intro w
      have hw : (w : V) ≠ j := w.2
      change 0 < x' w
      rw [hval]
      by_cases b : (w : V) = i
      · simp [b, hne]; exact add_pos (hx i) (hx j)
      · simp [b, hw, hx]
    · intro I hI
      have h := hc (I.map f) (by
        intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
        obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
        exact hI a' ha' b' hb' hab)
      rwa [card_map] at h
    · rw [hl]; exact hD
    · rw [hl, hl, hb]; exact heq
  by_contra hnc
  obtain ⟨hE, hB⟩ := ordered hx hc hD heq (fun i j h e => hnc (htw i j h e))
  obtain ⟨U, hU⟩ := bipartition (fun v => Ev G x v (phi (k + 1))) hE hB
  exact hnc (finish hx hc hD heq hU)

/-- The equality case in terms of the coefficients. -/
theorem graph_top_cluster (G : SimpleGraph V) (hx : ∀ v, 0 < x v) (hr : 0 < G.indepNum)
    (heq : coeff G x (G.indepNum - 1) / coeff G x G.indepNum = ∑ v, x v / closed G x v ^ 2) :
    Cluster G := by
  obtain ⟨k, hk⟩ : ∃ k, G.indepNum = k + 1 := ⟨G.indepNum - 1, by omega⟩
  have hD := (rank_positive G hx).top
  rw [hk] at hD heq
  rw [Nat.add_sub_cancel, div_eq_iff hD.ne'] at heq
  simp only [closed_eq, ← lev_eq] at hD heq
  refine rigid k _ V rfl G x hx ?_ hD heq
  intro I hI
  have h := ((indep_iff_isIndepSet G I).1 hI).card_le_indepNum
  rwa [hk] at h

end TopSizes
