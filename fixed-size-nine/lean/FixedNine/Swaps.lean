import FixedNine.Overlap

/-!
# Exchanges of one vertex

`gg` bounds the change of a difference of two reciprocals. The losses of private exchanges are
charged to double hits with a selected neighbour of smaller degree.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Nine

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A difference of two reciprocal squares. -/
def gd (i j : ℕ) (x : ℝ) : ℝ := 1 / (i + x) ^ 2 - 1 / (j + x) ^ 2

theorem gd_anti {i j : ℕ} (hij : i ≤ j) {x y : ℝ} (hx : -(i : ℝ) < x) (h : x ≤ y) :
    gd i j y ≤ gd i j x := by
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have a : 0 < (i : ℝ) + x := by linarith
  have b : 0 < (i : ℝ) + y := by linarith
  have a' : 0 < (j : ℝ) + x := by linarith
  have b' : 0 < (j : ℝ) + y := by linarith
  have e1 : 1 / ((i : ℝ) + x) ^ 2 - 1 / (i + y) ^ 2 =
      ((y - x) / ((i + x) * (i + y))) * (1 / (i + x) + 1 / (i + y)) := by field_simp; ring
  have e2 : 1 / ((j : ℝ) + x) ^ 2 - 1 / (j + y) ^ 2 =
      ((y - x) / ((j + x) * (j + y))) * (1 / (j + x) + 1 / (j + y)) := by field_simp; ring
  have p1 : (y - x) / (((j : ℝ) + x) * (j + y)) ≤ (y - x) / ((i + x) * (i + y)) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul (by linarith) (by linarith) b.le a'.le)
  have p2 : 1 / ((j : ℝ) + x) + 1 / (j + y) ≤ 1 / (i + x) + 1 / (i + y) :=
    add_le_add (one_div_le_one_div_of_le a (by linarith)) (one_div_le_one_div_of_le b (by linarith))
  have := mul_le_mul p1 p2 (by positivity) (div_nonneg (by linarith) (by positivity))
  unfold gd
  linarith

theorem gd_nonneg {i j : ℕ} (hij : i ≤ j) {x : ℝ} (hx : -(i : ℝ) < x) : 0 ≤ gd i j x := by
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have a : 0 < (i : ℝ) + x := by linarith
  unfold gd
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ a.le (by linarith) 2)

/-- Change of the difference of two reciprocals. -/
theorem gd_change {i j : ℕ} (hi : 0 < i) {c c' s t : ℝ} (hc : 0 ≤ c) (h : c ≤ c') (hs : i ≤ s)
    (hst : s ≤ t) (ht : t ≤ j) : 0 ≤ (1 / (c + s) - 1 / (c + t)) - (1 / (c' + s) - 1 / (c' + t)) ∧
      (1 / (c + s) - 1 / (c + t)) - (1 / (c' + s) - 1 / (c' + t)) ≤ (c' - c) * gd i j c := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hc' : 0 ≤ c' := hc.trans h
  have d : 0 ≤ c' - c := by linarith
  have e (s : ℝ) (hs : i ≤ s) : 1 / (c + s) - 1 / (c' + s) =
      (c' - c) * (1 / ((c + s) * (c' + s))) := by
    have : 0 < c + s := by linarith
    have : 0 < c' + s := by linarith
    field_simp; ring
  have mono (s t : ℝ) (hs : i ≤ s) (hst : s ≤ t) :
      1 / ((c + t) * (c' + t)) ≤ 1 / ((c + s) * (c' + s)) := by
    have : 0 < c + s := by linarith
    have : 0 < c' + s := by linarith
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  have e1 := e s hs
  have e2 := e t (by linarith)
  have m1 := mul_le_mul_of_nonneg_left (mono s t hs hst) d
  have m2 := mul_le_mul_of_nonneg_left (mono i s le_rfl hs) d
  have m3 := mul_le_mul_of_nonneg_left (mono t j (by linarith) ht) d
  refine ⟨by linarith, ?_⟩
  have a1 : 0 < c + (i : ℝ) := by linarith
  have a2 : 0 < c' + (i : ℝ) := by linarith
  have b1 : 0 < c + (j : ℝ) := by linarith
  have b2 : 0 < c' + (j : ℝ) := by linarith
  have ij : (i : ℝ) ≤ j := by linarith
  have key : (c' - c) * (1 / ((c + i) * (c' + i))) - (c' - c) * (1 / ((c + j) * (c' + j))) ≤
      (c' - c) * gd i j c := by
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ d
    have q := mul_le_mul (mul_le_mul_of_nonneg_left (mono i j le_rfl ij) d)
      (one_div_le_one_div_of_le a1 (by linarith : c + i ≤ c + j)) (by positivity) (by positivity)
    have z (s : ℝ) (h1 : 0 < c + s) (h2 : 0 < c' + s) : 1 / (s + c) ^ 2 - 1 / ((c + s) * (c' + s)) =
        (c' - c) * (1 / ((c + s) * (c' + s))) * (1 / (c + s)) := by
      have : 0 < s + c := by linarith
      field_simp; ring
    have z1 := z i a1 a2
    have z2 := z j b1 b2
    unfold gd
    linarith
  linarith

def gg (x : ℝ) : ℝ := gd 2 10 x

theorem gg_anti {x y : ℝ} (hx : -2 < x) (h : x ≤ y) : gg y ≤ gg x :=
  gd_anti (by norm_num) (by exact_mod_cast hx) h

theorem gg_nonneg {x : ℝ} (hx : -2 < x) : 0 ≤ gg x := gd_nonneg (by norm_num) (by exact_mod_cast hx)

theorem recip_change {c c' s t : ℝ} (hc : 0 ≤ c) (h : c ≤ c') (hs : 2 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 10) : 0 ≤ (1 / (c + s) - 1 / (c + t)) - (1 / (c' + s) - 1 / (c' + t)) ∧
      (1 / (c + s) - 1 / (c + t)) - (1 / (c' + s) - 1 / (c' + t)) ≤ (c' - c) * gg c :=
  gd_change (by norm_num) hc h (by exact_mod_cast hs) hst (by exact_mod_cast ht)

theorem two_le_cd {a b : V} (h : G.Adj a b) : 2 ≤ cd G a := by
  have := card_pos.2 ⟨b, mem_nbo.2 h⟩
  rw [cd_eq]; omega

theorem card_avail (k : ℕ) (hk : 0 < k) (I : Finset V) :
    ((FreeVolume.avail G I).card : ℝ) = k * ratio G k I := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold ratio; field_simp

theorem ratio_lost' (hD : ∀ v, cd G v ≤ 10) {k : ℕ} {I J U : Finset V} {n : ℕ}
    (h : I \ J ⊆ U) (hU : U.card ≤ n) : ratio G k J - 10 * n / k ≤ ratio G k I := by
  have := ratio_lost hD (k := k) ((card_le_card h).trans hU)
  linarith

theorem two_le_ratio {k n : ℕ} (hk : 100 ≤ k) (hn : n ≤ 2) (I : Finset V) :
    -2 < ratio G k I - 10 * n / k := by
  have := ratio_nonneg (G := G) k I
  have hk' : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have : 10 * (n : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

/-- A vertex that becomes available after replacing `x` by `y`. -/
theorem new_avail {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {x y v : V} (hx : x ∈ I)
    (hyx : G.Adj x y) (hv : v ∈ FreeVolume.avail G (insert y (I.erase x)))
    (hv' : v ∉ FreeVolume.avail G I) : sel G I v = {x} ∧ v ∉ I ∧ ¬ G.Adj y v ∧ v ≠ y := by
  rw [mem_avail, disjoint_left] at hv
  rw [mem_avail, not_disjoint_iff] at hv'
  obtain ⟨a, ha, hav⟩ := hv'
  have h1 : ∀ b ∈ I, b ∈ nb G v → b = x := fun b hb hbv => by
    by_contra h
    exact hv (mem_insert_of_mem (mem_erase.2 ⟨h, hb⟩)) hbv
  obtain rfl := h1 a ha hav
  have hy := hv (mem_insert_self y _)
  rw [mem_nb] at hy
  push Not at hy
  have hne : v ≠ a := fun e => hy.2 (e ▸ hyx)
  have hvI : v ∉ I := fun h => hne (h1 v h (self_mem_nb G v))
  have hadj : G.Adj v a := (mem_nb.1 hav).resolve_left fun e => hne e.symm
  refine ⟨?_, hvI, fun h => hy.2 h.symm, fun e => hy.1 e.symm⟩
  ext b
  rw [mem_sel, mem_singleton]
  exact ⟨fun h => h1 b h.1 (mem_nb.2 (Or.inr h.2)), fun e => e ▸ ⟨hx, hadj⟩⟩

/-- **Private losses.** -/
theorem priv_cost (hD : ∀ v, cd G v ≤ 10) {k : ℕ} (hk : 100 ≤ k) :
    -∑ J ∈ ind G k, ∑ x ∈ univ.filter (fun x => Flag G J x),
      2 * ratio G k J * gg (ratio G k J - 20 / k) / (k - 1) ≤
    ∑ I ∈ ind G k, ∑ q ∈ univ.filter (fun q : V × V => Priv G I q.1 q.2),
        (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (100 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set T := (ind G k).sigma (fun I => univ.filter (fun q : V × V => Priv G I q.1 q.2)) with hT
  let σ : (Σ _ : Finset V, V × V) → (Σ _ : Finset V, V × V) := fun t =>
    ⟨insert t.2.2 (t.1.erase t.2.1), (t.2.2, t.2.1)⟩
  let f : (Σ _ : Finset V, V × V) → ℝ := fun t =>
    fr G (ratio G k t.1) t.2.1 - fr G (ratio G k t.1) t.2.2
  let N : (Σ _ : Finset V, V × V) → Finset V := fun t =>
    FreeVolume.avail G (insert t.2.2 (t.1.erase t.2.1)) \ FreeVolume.avail G t.1
  have fact : ∀ t ∈ T, t.1 ∈ ind G k ∧ Priv G t.1 t.2.1 t.2.2 := fun t ht => by
    obtain ⟨a, b⟩ := mem_sigma.1 ht
    exact ⟨a, (mem_filter.1 b).2⟩
  have m1 : ∀ t ∈ T, σ t ∈ T := by
    intro t ht
    obtain ⟨a, h1, h3, h4⟩ := fact t ht
    have hy : t.2.2 ∉ t.1.erase t.2.1 := fun e => disjoint_left.1 h4 e (self_mem_nb G _)
    refine mem_sigma.2 ⟨(swap_mem a h1 h4).1, mem_filter.2 ⟨mem_univ _, mem_insert_self _ _,
      mem_nb_comm.1 h3, ?_⟩⟩
    change Disjoint ((insert t.2.2 (t.1.erase t.2.1)).erase t.2.2) (nb G t.2.1)
    rw [erase_insert hy, disjoint_left]
    intro b hb hbx
    rcases mem_nb.1 hbx with rfl | h
    · exact notMem_erase _ _ hb
    · exact (mem_ind.1 a).1 _ h1 b (mem_of_mem_erase hb) h
  have m2 : ∀ t ∈ T, σ (σ t) = t := by
    intro t ht
    obtain ⟨a, h1, h3, h4⟩ := fact t ht
    obtain ⟨I, x, y⟩ := t
    exact Sigma.ext (swap_mem a h1 h4).2 HEq.rfl
  set Tp := T.filter (fun t => cd G t.2.2 < cd G t.2.1) with hTp
  set Tn := T.filter (fun t => cd G t.2.1 < cd G t.2.2) with hTn
  have split : ∑ t ∈ T, f t = ∑ t ∈ Tp, (f t + f (σ t)) := by
    have s1 : ∑ t ∈ Tn, f t = ∑ t ∈ Tp, f (σ t) := by
      refine (sum_bij' (fun t _ => σ t) (fun t _ => σ t) ?_ ?_ ?_ ?_ ?_).symm
      · intro t ht
        obtain ⟨a, b⟩ := mem_filter.1 ht
        exact mem_filter.2 ⟨m1 t a, b⟩
      · intro t ht
        obtain ⟨a, b⟩ := mem_filter.1 ht
        exact mem_filter.2 ⟨m1 t a, b⟩
      · exact fun t ht => m2 t (mem_filter.1 ht).1
      · exact fun t ht => m2 t (mem_filter.1 ht).1
      · exact fun t _ => rfl
    rw [sum_add_distrib, ← s1, hTp, hTn, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rcases lt_trichotomy (cd G t.2.1) (cd G t.2.2) with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_left h, zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [f, fr, h]; ring
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
  have low : ∀ t ∈ Tp, -(∑ _v ∈ N t, gg (ratio G k t.1) / k) ≤ f t + f (σ t) := by
    intro t ht
    obtain ⟨htT, hlt⟩ := mem_filter.1 ht
    have hadj : G.Adj t.2.1 t.2.2 := (mem_nb.1 (fact t htT).2.2.1).resolve_left fun e => by
      rw [e] at hlt; exact lt_irrefl _ hlt
    have hc := ratio_nonneg (G := G) k t.1
    have hc' := ratio_nonneg (G := G) k (insert t.2.2 (t.1.erase t.2.1))
    have a1 : (2 : ℝ) ≤ cd G t.2.2 := by exact_mod_cast two_le_cd hadj.symm
    have a2 : (cd G t.2.2 : ℝ) ≤ cd G t.2.1 := by exact_mod_cast hlt.le
    have a3 : (cd G t.2.1 : ℝ) ≤ 10 := by exact_mod_cast hD _
    have g0 := gg_nonneg (x := ratio G k t.1) (by linarith)
    rw [sum_const, nsmul_eq_mul]
    simp only [f, σ, fr]
    rcases le_total (ratio G k t.1) (ratio G k (insert t.2.2 (t.1.erase t.2.1))) with h | h
    · have r := (recip_change hc h a1 a2 a3).2
      have d : ratio G k (insert t.2.2 (t.1.erase t.2.1)) - ratio G k t.1 ≤ (N t).card / k := by
        have h3 := card_le_card (subset_union_left (s₁ := FreeVolume.avail G
          (insert t.2.2 (t.1.erase t.2.1))) (s₂ := FreeVolume.avail G t.1))
        rw [← sdiff_union_self_eq_union] at h3
        have h4 := h3.trans (card_union_le _ _)
        have h5 : ((FreeVolume.avail G (insert t.2.2 (t.1.erase t.2.1))).card : ℝ) ≤
            (N t).card + (FreeVolume.avail G t.1).card := by exact_mod_cast h4
        unfold ratio
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hk0.le
      have := mul_le_mul_of_nonneg_right d g0
      have e : ((N t).card : ℝ) * (gg (ratio G k t.1) / k) = (N t).card / k * gg (ratio G k t.1) := by
        ring
      rw [e]; linarith
    · have r := (recip_change hc' h a1 a2 a3).1
      have : 0 ≤ ((N t).card : ℝ) * (gg (ratio G k t.1) / k) := by positivity
      linarith
  -- the charges
  set K : Finset (Σ _ : (Σ _ : Finset V, V × V), Σ _ : V, V) :=
    Tp.sigma (fun t => (N t).sigma fun _ => t.1.erase t.2.1) with hK
  set R : Finset (Σ _ : Finset V, V) :=
    (ind G k).sigma (fun J => univ.filter (fun x => Flag G J x)) with hR
  let key : (Σ _ : (Σ _ : Finset V, V × V), Σ _ : V, V) → (Σ _ : Finset V, V) := fun q =>
    ⟨repl q.1.1 {q.1.2.1, q.2.2} {q.1.2.2, q.2.1}, q.1.2.1⟩
  have fK : ∀ q ∈ K, q.1.1 ∈ ind G k ∧ q.1.2.1 ∈ q.1.1 ∧ q.2.2 ∈ q.1.1 ∧ q.2.2 ≠ q.1.2.1 ∧
      sel G q.1.1 q.1.2.2 = {q.1.2.1} ∧ sel G q.1.1 q.2.1 = {q.1.2.1} ∧ ¬ G.Adj q.1.2.2 q.2.1 ∧
      q.2.1 ≠ q.1.2.2 ∧ cd G q.1.2.2 < cd G q.1.2.1 := by
    intro q hq
    obtain ⟨ht, h⟩ := mem_sigma.1 hq
    obtain ⟨hv, hj⟩ := mem_sigma.1 h
    obtain ⟨ht, hlt⟩ := mem_filter.1 ht
    obtain ⟨a, h1, h3, h4⟩ := fact _ ht
    have hne : q.1.2.2 ≠ q.1.2.1 := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    have hadj : G.Adj q.1.2.1 q.1.2.2 := (mem_nb.1 h3).resolve_left hne
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    obtain ⟨n1, n2, n3, n4⟩ := new_avail a h1 hadj hv1 hv2
    obtain ⟨j1, j2⟩ := mem_erase.1 hj
    refine ⟨a, h1, j2, j1, ?_, n1, n3, n4, hlt⟩
    ext b
    rw [mem_sel, mem_singleton]
    constructor
    · rintro ⟨hb, hba⟩
      by_contra hbx
      exact disjoint_left.1 h4 (mem_erase.2 ⟨hbx, hb⟩) (mem_nb.2 (Or.inr hba))
    · rintro rfl; exact ⟨h1, hadj.symm⟩
  have mo : ∀ q ∈ K, (∀ w ∈ ({q.1.2.2, q.2.1} : Finset V), w ∉ q.1.1) ∧
      ({q.1.2.1, q.2.2} : Finset V) ⊆ q.1.1 ∧
      repl q.1.1 {q.1.2.1, q.2.2} {q.1.2.2, q.2.1} ∈ ind G k ∧
      sel G (repl q.1.1 {q.1.2.1, q.2.2} {q.1.2.2, q.2.1}) q.1.2.1 = {q.1.2.2, q.2.1} ∧
      q.2.2 ∈ FreeVolume.avail G (repl q.1.1 {q.1.2.1, q.2.2} {q.1.2.2, q.2.1}) := by
    intro q hq
    obtain ⟨a, h1, h3, h4, h5, h6, h7, h8, h9⟩ := fK q hq
    have hout : ∀ w ∈ ({q.1.2.2, q.2.1} : Finset V), w ∉ q.1.1 := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact notMem_of_sel a (by rw [h5]; exact singleton_nonempty _)
      · rw [mem_singleton.1 hw]; exact notMem_of_sel a (by rw [h6]; exact singleton_nonempty _)
    have hsub : ({q.1.2.1, q.2.2} : Finset V) ⊆ q.1.1 :=
      insert_subset h1 (singleton_subset_iff.2 h3)
    have hsel : ∀ w ∈ ({q.1.2.2, q.2.1} : Finset V), sel G q.1.1 w = {q.1.2.1} := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact h5
      · rw [mem_singleton.1 hw]; exact h6
    refine ⟨hout, hsub, repl_mem a hsub hout (fun w hw => ?_) ?_ ?_, ?_, ?_⟩
    · rw [hsel w hw]; simp
    · intro b hb d hd
      simp only [mem_insert, mem_singleton] at hb hd
      rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
      · exact G.irrefl
      · exact h7
      · exact fun h => h7 h.symm
      · exact G.irrefl
    · rw [card_pair h8.symm, card_pair h4.symm]
    · rw [sel_repl a h1]
      refine filter_true_of_mem fun w hw => ?_
      exact (mem_sel.1 (by rw [hsel w hw]; simp : q.1.2.1 ∈ sel G q.1.1 w)).2.symm
    · rw [mem_avail, disjoint_left]
      intro b hb hbj
      rcases mem_union.1 hb with hb | hb
      · obtain ⟨hb, hb'⟩ := mem_sdiff.1 hb
        rcases mem_nb.1 hbj with rfl | h
        · exact hb' (by simp)
        · exact (mem_ind.1 a).1 _ h3 b hb h
      · rcases mem_nb.1 hbj with rfl | h
        · exact hout _ hb h3
        · have : q.2.2 ∈ sel G q.1.1 b := mem_sel.2 ⟨h3, h.symm⟩
          rw [hsel b hb] at this
          exact h4 (mem_singleton.1 this)
  have main := charge K R key ?_ (fun q => gg (ratio G k q.1.1) / k / (k - 1))
    (fun r => 2 * (FreeVolume.avail G r.1).card)
    (fun r => gg (ratio G k r.1 - 20 / k) / k / (k - 1)) ?_ ?_ ?_
  · have e1 : ∑ q ∈ K, gg (ratio G k q.1.1) / k / (k - 1) =
        ∑ t ∈ Tp, ∑ _v ∈ N t, gg (ratio G k t.1) / k := by
      rw [hK, sum_sigma]
      refine sum_congr rfl fun t ht => ?_
      rw [sum_sigma]
      refine sum_congr rfl fun v _ => ?_
      obtain ⟨a, h1, _⟩ := fact t (mem_filter.1 ht).1
      have hc : ((t.1.erase t.2.1).card : ℝ) = k - 1 := by
        rw [card_erase_of_mem h1, (mem_ind.1 a).2, Nat.cast_sub (by omega)]; simp
      change ∑ _j ∈ t.1.erase t.2.1, gg (ratio G k t.1) / k / ((k : ℝ) - 1) = _
      rw [sum_const, nsmul_eq_mul, hc]
      field_simp
    rw [e1, hR, sum_sigma] at main
    have e2 : ∑ J ∈ ind G k, ∑ x ∈ univ.filter (fun x => Flag G J x),
        ((2 * (FreeVolume.avail G J).card : ℕ) : ℝ) *
          (gg (ratio G k J - 20 / k) / k / (k - 1)) =
        ∑ J ∈ ind G k, ∑ x ∈ univ.filter (fun x => Flag G J x),
          2 * ratio G k J * gg (ratio G k J - 20 / k) / (k - 1) := by
      refine sum_congr rfl fun J _ => sum_congr rfl fun x _ => ?_
      rw [Nat.cast_mul, card_avail k (by omega)]
      push_cast; field_simp
    rw [e2] at main
    have e3 : ∑ I ∈ ind G k, ∑ q ∈ univ.filter (fun q : V × V => Priv G I q.1 q.2),
        (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) = ∑ t ∈ T, f t := by rw [hT, sum_sigma]
    rw [e3, split]
    have := sum_le_sum low
    rw [sum_neg_distrib] at this
    linarith
  · intro q hq
    obtain ⟨m1, m2, m3, m4, m5⟩ := mo q hq
    obtain ⟨a, h1, h3, h4, h5, h6, h7, h8, h9⟩ := fK q hq
    refine mem_sigma.2 ⟨m3, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    change Flag G (repl q.1.1 {q.1.2.1, q.2.2} {q.1.2.2, q.2.1}) q.1.2.1
    unfold Flag
    rw [m4]
    exact ⟨card_pair h8.symm, q.1.2.2, by simp, h9⟩
  · intro r _
    have := gg_nonneg (two_le_ratio (G := G) hk le_rfl r.1)
    norm_num at this
    positivity
  · intro q hq
    obtain ⟨a, h1, h3, h4, _⟩ := fK q hq
    have := ratio_lost' hD (k := k) (repl_lost (I := q.1.1) (U := {q.1.2.1, q.2.2})
      (W := {q.1.2.2, q.2.1})) (n := 2) (card_pair h4.symm).le
    have g := gg_anti (two_le_ratio (G := G) hk le_rfl _) this
    norm_num at g
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right g hk0.le) hk1.le
  · intro r hr Q hQ hQr
    have hrc : (sel G r.1 r.2).card = 2 := (mem_filter.1 (mem_sigma.1 hr).2).2.1
    rw [← hrc, ← card_product]
    apply card_le_card_of_injOn (fun q => (q.1.2.2, q.2.2))
    · intro q hq
      obtain rfl := hQr q hq
      obtain ⟨m1, m2, m3, m4, m5⟩ := mo q (hQ hq)
      refine mem_coe.2 (mem_product.2 ⟨?_, m5⟩)
      change q.1.2.2 ∈ sel G _ q.1.2.1
      rw [m4]; simp
    · intro q hq q' hq' heq
      obtain ⟨m1, m2, m3, m4, m5⟩ := mo q (hQ hq)
      obtain ⟨m1', m2', m3', m4', m5'⟩ := mo q' (hQ hq')
      have n := (fK q (hQ hq)).2.2.2.2.2.2.2.1
      have kk : key q = key q' := (hQr q hq).trans (hQr q' hq').symm
      obtain ⟨⟨I, x, y⟩, v, j⟩ := q
      obtain ⟨⟨I', x', y'⟩, v', j'⟩ := q'
      simp only [key, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at kk heq m1 m2 m4 m1' m2' m4' n
      obtain ⟨k1, rfl⟩ := kk
      obtain ⟨rfl, rfl⟩ := heq
      rw [k1, m4'] at m4
      have hv : v = v' := by
        have : v ∈ ({y, v'} : Finset V) := by rw [m4]; simp
        exact (mem_insert.1 this).elim (fun h => absurd h n) mem_singleton.1
      subst hv
      have u := repl_undo m2 m1
      rw [k1, repl_undo m2' m1'] at u
      subst u
      rfl

end FixedSize.Nine
