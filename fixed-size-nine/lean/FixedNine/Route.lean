import FixedNine.Free

/-!
# Charging the losses of exchanges with available vertices

Every selected vertex `x` of an independent set `K` with `k + 1` vertices that lies on an induced path
sends one unit to vertices
with several selected neighbours, in `K` or in a set obtained from `K` by one or two exchanges.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Nine

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The neighbours form a clique. -/
def Sm (x : V) : Prop := ∀ a ∈ nbo G x, ∀ b ∈ nbo G x, a ≠ b → G.Adj a b

/-- Clique neighbourhoods outside complete components. -/
def Sp (x : V) : Prop := OnPath G x ∧ Sm G x

/-- The charges that arrive at `z`, where `a` is the order of the complete components. -/
def dm (a k : ℕ) (K : Finset V) (z : V) : ℝ :=
  ((cd G z - 1 : ℕ) : ℝ) * Gam 9 a (ratio G k K) +
  (if (sel G K z).card = 2 then ratio G k K * Gam 10 a (ratio G k K - 20 / k) else 0) +
  (if Flag G K z then max (8 + ratio G k K) (2 * ratio G k K) *
    Gam 9 a (ratio G k K - 10 / k) else 0)

variable {G}

theorem one_lt_ratio {k n : ℕ} (hk : 100 ≤ k) (hn : n ≤ 2) (I : Finset V) :
    -1 < ratio G k I - 10 * n / k := by
  have := ratio_nonneg (G := G) k I
  have hk' : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have : 10 * (n : ℝ) / k ≤ 1 / 5 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

theorem exists_path {x : V} (h : Sp G x) :
    ∃ y z, G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z ∧ x ≠ z := by
  obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := h.1
  rcases h5 with rfl | rfl | rfl
  · exact ⟨b, c, h2.symm, h3, h4, h1⟩
  · exact absurd (h.2 a (mem_nbo.2 h2) c (mem_nbo.2 h3) h1) h4
  · exact ⟨b, a, h3.symm, h2, fun e => h4 e.symm, h1.symm⟩

/-- A vertex with a clique as neighbourhood has smaller degree than the middle of the path. -/
theorem Sm.lt {x y z : V} (h : Sm G x) (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : ¬ G.Adj x z)
    (h4 : x ≠ z) : cd G x < cd G y := by
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨z, mem_nb.2 (Or.inr h2), fun e => ?_⟩
    exact (mem_nb.1 e).elim (fun e => h4 e.symm) h3
  · intro a ha
    rcases mem_nb.1 ha with rfl | ha
    · exact mem_nb.2 (Or.inr h1.symm)
    · by_cases e : a = y
      · exact mem_nb.2 (Or.inl e)
      · exact mem_nb.2 (Or.inr (h y (mem_nbo.2 h1) a (mem_nbo.2 ha) (Ne.symm e)))

theorem sole {K : Finset V} {x a : V} (hx : x ∈ K) (hm : ¬ (multi G K x).Nonempty)
    (ha : G.Adj x a) : sel G K a = {x} := by
  have hxa : x ∈ sel G K a := mem_sel.2 ⟨hx, ha.symm⟩
  have : ¬ 2 ≤ (sel G K a).card := fun h => hm ⟨a, mem_multi.2 ⟨ha, h⟩⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.2 hxa) (by rw [card_singleton]; omega)).symm

theorem sel_repl_one {K U : Finset V} {x y z : V} (hy : sel G K y = {x}) (hx : x ∉ U)
    (hz : G.Adj y z) : sel G (repl K U {z}) y = {x, z} := by
  have hxy : x ∈ sel G K y := by rw [hy]; simp
  ext a
  simp only [mem_sel, repl, mem_union, mem_sdiff, mem_singleton, mem_insert]
  constructor
  · rintro ⟨h | h, ha⟩
    · have : a ∈ sel G K y := mem_sel.2 ⟨h.1, ha⟩
      rw [hy] at this; exact Or.inl (mem_singleton.1 this)
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨(mem_sel.1 hxy).1, hx⟩, (mem_sel.1 hxy).2⟩
    · exact ⟨Or.inr rfl, hz⟩

section

variable (hD : ∀ v, cd G v ≤ 10) {a : ℕ} (ha : a ≤ 10) {k : ℕ} (hk : 100 ≤ k) (yP zP vP wP : V → V)
  (hP : ∀ x, Sp G x → G.Adj x (yP x) ∧ G.Adj (yP x) (zP x) ∧ ¬ G.Adj x (zP x) ∧ x ≠ zP x)
  (hW : ∀ x, ¬ Sm G x → G.Adj x (vP x) ∧ G.Adj x (wP x) ∧ vP x ≠ wP x ∧ ¬ G.Adj (vP x) (wP x))

omit [Fintype V] in
theorem gg0 [Fintype V] {G : SimpleGraph V} (b a k : ℕ) (K : Finset V) :
    0 ≤ Gam b a (ratio G k K) := Gam_nonneg (by have := ratio_nonneg (G := G) k K; linarith)

include hP in
/-- Direct charges. -/
theorem direct_charge : ∑ K ∈ ind G (k + 1), ∑ _x ∈ K.filter (fun x => (multi G K x).Nonempty ∨
      Sp G x ∧ 2 ≤ (sel G K (zP x)).card), Gam 9 a (ratio G k K) ≤
    ∑ K ∈ ind G (k + 1), ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G K z).card),
      ((cd G z - 1 : ℕ) : ℝ) * Gam 9 a (ratio G k K) := by
  have ex : ∀ (K : Finset V) (x : V), ∃ z, (multi G K x).Nonempty → z ∈ multi G K x := by
    intro K x
    by_cases h : (multi G K x).Nonempty
    · exact ⟨_, fun _ => h.choose_spec⟩
    · exact ⟨x, fun h' => absurd h' h⟩
  choose zA hA using ex
  set A : Finset (Σ _ : Finset V, V) := (ind G (k + 1)).sigma fun K =>
    K.filter (fun x => (multi G K x).Nonempty ∨ Sp G x ∧ 2 ≤ (sel G K (zP x)).card) with hAd
  set R : Finset (Σ _ : Finset V, V) := (ind G (k + 1)).sigma fun K =>
    univ.filter (fun z => 2 ≤ (sel G K z).card) with hR
  let key : (Σ _ : Finset V, V) → (Σ _ : Finset V, V) := fun q =>
    ⟨q.1, if (multi G q.1 q.2).Nonempty then zA q.1 q.2 else zP q.2⟩
  have fact : ∀ q ∈ A, q.1 ∈ ind G (k + 1) ∧ q.2 ∈ q.1 ∧ ((multi G q.1 q.2).Nonempty ∨
      Sp G q.2 ∧ 2 ≤ (sel G q.1 (zP q.2)).card) := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    exact ⟨h1, mem_filter.1 h2⟩
  have main := charge A R key ?_ (fun q => Gam 9 a (ratio G k q.1)) (fun r => cd G r.2 - 1)
    (fun r => Gam 9 a (ratio G k r.1)) (fun r _ => gg0 9 a k r.1) (fun q _ => le_rfl) ?_
  · rw [hAd, hR, sum_sigma, sum_sigma] at main
    exact main
  · intro q hq
    obtain ⟨h1, h2, h3⟩ := fact q hq
    refine mem_sigma.2 ⟨h1, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    change 2 ≤ (sel G q.1 (if (multi G q.1 q.2).Nonempty then zA q.1 q.2 else zP q.2)).card
    split_ifs with h
    · exact (mem_multi.1 (hA _ _ h)).2
    · exact (h3.resolve_left h).2
  · intro r hr Q hQ hQr
    have e := cd_eq (G := G) r.2
    rw [show cd G r.2 - 1 = (nbo G r.2).card by omega]
    have side : ∀ q ∈ Q, q.1 = r.1 ∧ q.2 ∈ q.1 ∧ (¬ (multi G q.1 q.2).Nonempty →
        yP q.2 ∉ q.1 ∧ sel G q.1 (yP q.2) = {q.2}) := by
      intro q hq
      obtain ⟨h1, h2, h3⟩ := fact q (hQ hq)
      refine ⟨by rw [← hQr q hq], h2, fun h => ?_⟩
      have p := hP _ (h3.resolve_left h).1
      have s := sole h2 h p.1
      exact ⟨notMem_of_sel h1 (by rw [s]; exact singleton_nonempty _), s⟩
    apply card_le_card_of_injOn (fun q => if (multi G q.1 q.2).Nonempty then q.2 else yP q.2)
    · intro q hq
      obtain ⟨h1, h2, h3⟩ := fact q (hQ hq)
      obtain rfl := hQr q hq
      refine mem_coe.2 (mem_nbo.2 ?_)
      simp only [key]
      split_ifs with h
      · exact (mem_multi.1 (hA _ _ h)).1.symm
      · exact (hP _ (h3.resolve_left h).1).2.1.symm
    · intro q hq q' hq' heq
      obtain ⟨a1, a2, a3⟩ := side q hq
      obtain ⟨b1, b2, b3⟩ := side q' hq'
      have h12 : q.1 = q'.1 := a1.trans b1.symm
      refine Sigma.ext h12 (heq_of_eq ?_)
      simp only at heq
      split_ifs at heq with h h' h'
      · exact heq
      · exact absurd (heq ▸ h12 ▸ a2) (b3 h').1
      · exact absurd (heq ▸ h12 ▸ b2) (a3 h).1
      · have := (a3 h).2
        rw [h12, heq, (b3 h').2] at this
        exact (singleton_injective this).symm

include hD ha hk hW in
/-- Two nonadjacent private neighbours. -/
theorem wide_charge : ∑ K ∈ ind G (k + 1), ∑ _x ∈ K.filter (fun x => ¬ (multi G K x).Nonempty ∧
      ¬ Sm G x), Gam 10 a (ratio G k K) ≤
    ∑ K ∈ ind G (k + 1), ∑ _z ∈ univ.filter (fun z => (sel G K z).card = 2),
      ratio G k K * Gam 10 a (ratio G k K - 20 / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set A : Finset (Σ _ : Finset V, Σ _ : V, V) := (ind G (k + 1)).sigma fun K =>
    (K.filter (fun x => ¬ (multi G K x).Nonempty ∧ ¬ Sm G x)).sigma fun x => K.erase x with hAd
  set R : Finset (Σ _ : Finset V, V) := (ind G (k + 1)).sigma fun K =>
    univ.filter (fun z => (sel G K z).card = 2) with hR
  let key : (Σ _ : Finset V, Σ _ : V, V) → (Σ _ : Finset V, V) := fun q =>
    ⟨repl q.1 {q.2.1, q.2.2} {vP q.2.1, wP q.2.1}, q.2.1⟩
  have fact : ∀ q ∈ A, q.1 ∈ ind G (k + 1) ∧ q.2.1 ∈ q.1 ∧ q.2.2 ∈ q.1 ∧ q.2.2 ≠ q.2.1 ∧
      (∀ w ∈ ({vP q.2.1, wP q.2.1} : Finset V), sel G q.1 w = {q.2.1}) ∧
      vP q.2.1 ≠ wP q.2.1 ∧ ¬ G.Adj (vP q.2.1) (wP q.2.1) := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    obtain ⟨h2, h3⟩ := mem_sigma.1 h2
    obtain ⟨h2, h4, h5⟩ := mem_filter.1 h2
    obtain ⟨h3, h6⟩ := mem_erase.1 h3
    obtain ⟨p1, p2, p3, p4⟩ := hW _ h5
    refine ⟨h1, h2, h6, h3, fun w hw => ?_, p3, p4⟩
    rcases mem_insert.1 hw with rfl | hw
    · exact sole h2 h4 p1
    · rw [mem_singleton.1 hw]; exact sole h2 h4 p2
  have mo : ∀ q ∈ A, (∀ w ∈ ({vP q.2.1, wP q.2.1} : Finset V), w ∉ q.1) ∧
      ({q.2.1, q.2.2} : Finset V) ⊆ q.1 ∧
      repl q.1 {q.2.1, q.2.2} {vP q.2.1, wP q.2.1} ∈ ind G (k + 1) ∧
      sel G (repl q.1 {q.2.1, q.2.2} {vP q.2.1, wP q.2.1}) q.2.1 = {vP q.2.1, wP q.2.1} ∧
      q.2.2 ∈ FreeVolume.avail G (repl q.1 {q.2.1, q.2.2} {vP q.2.1, wP q.2.1}) := by
    intro q hq
    obtain ⟨a, h1, h3, h4, hsel, h8, h7⟩ := fact q hq
    have hout : ∀ w ∈ ({vP q.2.1, wP q.2.1} : Finset V), w ∉ q.1 := fun w hw =>
      notMem_of_sel a (by rw [hsel w hw]; exact singleton_nonempty _)
    have hsub : ({q.2.1, q.2.2} : Finset V) ⊆ q.1 := insert_subset h1 (singleton_subset_iff.2 h3)
    refine ⟨hout, hsub, repl_mem a hsub hout (fun w hw => ?_) ?_ ?_, ?_, ?_⟩
    · rw [hsel w hw]; simp
    · intro b hb d hd
      simp only [mem_insert, mem_singleton] at hb hd
      rcases hb with rfl | rfl <;> rcases hd with rfl | rfl
      · exact G.irrefl
      · exact h7
      · exact fun h => h7 h.symm
      · exact G.irrefl
    · rw [card_pair h8, card_pair h4.symm]
    · rw [sel_repl a h1]
      refine filter_true_of_mem fun w hw => ?_
      exact (mem_sel.1 (by rw [hsel w hw]; simp : q.2.1 ∈ sel G q.1 w)).2.symm
    · rw [mem_avail, disjoint_left]
      intro b hb hbj
      rcases mem_union.1 hb with hb | hb
      · obtain ⟨hb, hb'⟩ := mem_sdiff.1 hb
        rcases mem_nb.1 hbj with rfl | h
        · exact hb' (by simp)
        · exact (mem_ind.1 a).1 _ h3 b hb h
      · rcases mem_nb.1 hbj with rfl | h
        · exact hout _ hb h3
        · have : q.2.2 ∈ sel G q.1 b := mem_sel.2 ⟨h3, h.symm⟩
          rw [hsel b hb] at this
          exact h4 (mem_singleton.1 this)
  have main := charge A R key ?_ (fun q => Gam 10 a (ratio G k q.1) / k)
    (fun r => (FreeVolume.avail G r.1).card) (fun r => Gam 10 a (ratio G k r.1 - 20 / k) / k) ?_ ?_ ?_
  · rw [hAd, hR, sum_sigma, sum_sigma] at main
    refine le_trans (le_of_eq ?_) (main.trans (le_of_eq ?_))
    · refine sum_congr rfl fun K hK => ?_
      rw [sum_sigma]
      refine sum_congr rfl fun x hx => ?_
      change _ = ∑ _j ∈ K.erase x, Gam 10 a (ratio G k K) / k
      rw [sum_const, card_erase_of_mem (mem_filter.1 hx).1, (mem_ind.1 hK).2, nsmul_eq_mul,
        Nat.add_sub_cancel]
      field_simp
    · refine sum_congr rfl fun K _ => sum_congr rfl fun x _ => ?_
      change ((FreeVolume.avail G K).card : ℝ) * (Gam 10 a (ratio G k K - 20 / k) / k) = _
      rw [card_avail k (by omega)]
      field_simp
  · intro q hq
    obtain ⟨m1, m2, m3, m4, m5⟩ := mo q hq
    refine mem_sigma.2 ⟨m3, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    change (sel G (repl q.1 {q.2.1, q.2.2} {vP q.2.1, wP q.2.1}) q.2.1).card = 2
    rw [m4, card_pair (fact q hq).2.2.2.2.2.1]
  · intro r _
    have := Gam_nonneg (b := 10) (a := a) (one_lt_ratio (G := G) hk le_rfl r.1)
    norm_num at this
    positivity
  · intro q hq
    have h4 := (fact q hq).2.2.2.1
    have := ratio_lost' hD (k := k) (repl_lost (I := q.1) (U := {q.2.1, q.2.2})
      (W := {vP q.2.1, wP q.2.1})) (n := 2) (card_pair h4.symm).le
    have g := Gam_anti (b := 10) ha (one_lt_ratio (G := G) hk le_rfl _) this
    norm_num at g
    exact div_le_div_of_nonneg_right g hk0.le
  · intro r hr Q hQ hQr
    apply card_le_card_of_injOn (fun q => q.2.2)
    · intro q hq
      obtain rfl := hQr q hq
      exact mem_coe.2 (mo q (hQ hq)).2.2.2.2
    · intro q hq q' hq' heq
      obtain ⟨m1, m2, _⟩ := mo q (hQ hq)
      obtain ⟨m1', m2', _⟩ := mo q' (hQ hq')
      have kk : key q = key q' := (hQr q hq).trans (hQr q' hq').symm
      obtain ⟨K, x, j⟩ := q
      obtain ⟨K', x', j'⟩ := q'
      simp only [key, Sigma.mk.injEq, heq_eq_eq] at kk heq m1 m2 m1' m2'
      obtain ⟨k1, rfl⟩ := kk
      subst heq
      have u := repl_undo m2 m1
      rw [k1, repl_undo m2' m1'] at u
      subst u
      rfl

include hD ha hk hP in
/-- The end of the path has one selected neighbour. -/
theorem near_charge : ∑ K ∈ ind G (k + 1), ∑ _x ∈ K.filter (fun x => ¬ (multi G K x).Nonempty ∧
      Sp G x ∧ (sel G K (zP x)).card = 1), Gam 9 a (ratio G k K) ≤
    ∑ K ∈ ind G (k + 1), ∑ y ∈ univ.filter (fun y => Flag G K y),
      ∑ _x ∈ (sel G K y).filter (fun x => Sm G x ∧ ∃ w ∈ sel G K y, ¬ Sm G w),
        ((8 : ℕ) : ℝ) * Gam 9 a (ratio G k K - 10 / k) := by
  set A : Finset (Σ _ : Finset V, V) := (ind G (k + 1)).sigma fun K =>
    K.filter (fun x => ¬ (multi G K x).Nonempty ∧ Sp G x ∧ (sel G K (zP x)).card = 1) with hAd
  set R : Finset (Σ _ : Finset V, Σ _ : V, V) := (ind G (k + 1)).sigma fun K =>
    (univ.filter (fun y => Flag G K y)).sigma fun y =>
      (sel G K y).filter (fun x => Sm G x ∧ ∃ w ∈ sel G K y, ¬ Sm G w) with hR
  let key : (Σ _ : Finset V, V) → (Σ _ : Finset V, Σ _ : V, V) := fun q =>
    ⟨repl q.1 (sel G q.1 (zP q.2)) {zP q.2}, yP q.2, q.2⟩
  have fact : ∀ q ∈ A, q.1 ∈ ind G (k + 1) ∧ q.2 ∈ q.1 ∧ Sp G q.2 ∧
      (sel G q.1 (zP q.2)).card = 1 ∧ sel G q.1 (yP q.2) = {q.2} := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    obtain ⟨h2, h3, h4, h5⟩ := mem_filter.1 h2
    exact ⟨h1, h2, h4, h5, sole h2 h3 (hP _ h4).1⟩
  have mo : ∀ q ∈ A, (∀ w ∈ ({zP q.2} : Finset V), w ∉ q.1) ∧
      repl q.1 (sel G q.1 (zP q.2)) {zP q.2} ∈ ind G (k + 1) ∧
      sel G (repl q.1 (sel G q.1 (zP q.2)) {zP q.2}) (yP q.2) = {q.2, zP q.2} := by
    intro q hq
    obtain ⟨a, h1, h3, h4, h5⟩ := fact q hq
    obtain ⟨p1, p2, p3, p4⟩ := hP _ h3
    have hz : zP q.2 ∉ q.1 := notMem_of_sel a (card_pos.1 (by omega))
    refine ⟨fun w hw => by rw [mem_singleton.1 hw]; exact hz, repl_mem a (sel_subI _ _)
      (fun w hw => by rw [mem_singleton.1 hw]; exact hz)
      (fun w hw => by rw [mem_singleton.1 hw]) (fun b hb d hd => by
        rw [mem_singleton.1 hb, mem_singleton.1 hd]; exact G.irrefl) (by rw [h4, card_singleton]),
      sel_repl_one h5 (fun h => p3 (mem_sel.1 h).2.symm) p2⟩
  have main := charge A R key ?_ (fun q => Gam 9 a (ratio G k q.1)) (fun _ => 8)
    (fun r => Gam 9 a (ratio G k r.1 - 10 / k)) ?_ ?_ ?_
  · rw [hAd, hR] at main
    simpa only [sum_sigma] using main
  · intro q hq
    obtain ⟨a, h1, h3, h4, h5⟩ := fact q hq
    obtain ⟨p1, p2, p3, p4⟩ := hP _ h3
    obtain ⟨m1, m3, m4⟩ := mo q hq
    refine mem_sigma.2 ⟨m3, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨?_, h3.2, ?_⟩⟩⟩
    · change Flag G (repl q.1 (sel G q.1 (zP q.2)) {zP q.2}) (yP q.2)
      unfold Flag
      rw [m4]
      exact ⟨card_pair p4, q.2, by simp, h3.2.lt p1 p2 p3 p4⟩
    · change q.2 ∈ sel G (repl q.1 (sel G q.1 (zP q.2)) {zP q.2}) (yP q.2)
      rw [m4]; simp
    · refine ⟨zP q.2, ?_, fun hs => ?_⟩
      · change zP q.2 ∈ sel G (repl q.1 (sel G q.1 (zP q.2)) {zP q.2}) (yP q.2)
        rw [m4]; simp
      · obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < (sel G q.1 (zP q.2)).card)
        obtain ⟨j1, j2⟩ := mem_sel.1 hj
        have hyK : yP q.2 ∉ q.1 := notMem_of_sel a (by rw [h5]; exact singleton_nonempty _)
        have := hs (yP q.2) (mem_nbo.2 p2.symm) j (mem_nbo.2 j2) fun e => hyK (e ▸ j1)
        have : j ∈ sel G q.1 (yP q.2) := mem_sel.2 ⟨j1, this⟩
        rw [h5, mem_singleton] at this
        exact p3 (this ▸ j2.symm)
  · intro r _
    have := Gam_nonneg (b := 9) (a := a) (one_lt_ratio (G := G) hk (n := 1) (by omega) r.1)
    norm_num at this
    exact this
  · intro q hq
    obtain ⟨a, h1, h3, h4, h5⟩ := fact q hq
    have := ratio_lost' hD (k := k) (repl_lost (I := q.1) (U := sel G q.1 (zP q.2))
      (W := {zP q.2})) (n := 1) h4.le
    have g := Gam_anti (b := 9) ha (one_lt_ratio (G := G) hk (by omega) _) this
    norm_num at g
    exact g
  · intro r hr Q hQ hQr
    rcases Q.eq_empty_or_nonempty with rfl | ⟨q0, hq0⟩
    · simp
    have hx (q) (hq : q ∈ Q) : q.2 = r.2.2 ∧ yP q.2 = r.2.1 := by
      have := hQr q hq
      rw [← this]; exact ⟨rfl, rfl⟩
    have h3 := (fact q0 (hQ hq0)).2.2.1
    obtain ⟨p1, p2, p3, p4⟩ := hP _ h3
    rw [(hx q0 hq0).1] at p1 p2 p3 p4
    have hc : (powersetCard 1 ((nbo G (zP r.2.2)).erase (yP r.2.2))).card ≤ 8 := by
      rw [card_powersetCard, Nat.choose_one_right, card_erase_of_mem (mem_nbo.2 p2.symm)]
      have := cd_eq (G := G) (zP r.2.2)
      have := hD (zP r.2.2)
      omega
    refine le_trans ?_ hc
    apply card_le_card_of_injOn (fun q => sel G q.1 (zP r.2.2))
    · intro q hq
      obtain ⟨a, h1, h3, h4, h5⟩ := fact q (hQ hq)
      rw [(hx q hq).1] at h4 h5
      refine mem_coe.2 (mem_powersetCard.2 ⟨fun j hj => mem_erase.2 ⟨fun e => ?_, sel_sub _ _ hj⟩, h4⟩)
      have hyK : yP r.2.2 ∉ q.1 := notMem_of_sel a (by rw [h5]; exact singleton_nonempty _)
      exact hyK (e ▸ (mem_sel.1 hj).1)
    · intro q hq q' hq' heq
      obtain ⟨m1, m2, m3⟩ := mo q (hQ hq)
      obtain ⟨m1', m2', m3'⟩ := mo q' (hQ hq')
      have kk : key q = key q' := (hQr q hq).trans (hQr q' hq').symm
      have e2 : q.2 = q'.2 := (hx q hq).1.trans (hx q' hq').1.symm
      have hs : sel G q.1 (zP q.2) = sel G q'.1 (zP q'.2) := by
        rw [(hx q hq).1, (hx q' hq').1]; exact heq
      have k1 : repl q.1 (sel G q.1 (zP q.2)) {zP q.2} =
        repl q'.1 (sel G q'.1 (zP q'.2)) {zP q'.2} := congrArg Sigma.fst kk
      have u := repl_undo (sel_subI (G := G) q.1 (zP q.2)) m1
      rw [k1, hs, e2, repl_undo (sel_subI (G := G) q'.1 (zP q'.2)) m1'] at u
      exact Sigma.ext u.symm (heq_of_eq e2)

include hD ha hk hP in
/-- The end of the path is available. -/
theorem far_charge : ∑ K ∈ ind G (k + 1), ∑ _x ∈ K.filter (fun x => ¬ (multi G K x).Nonempty ∧
      Sp G x ∧ (sel G K (zP x)).card = 0), Gam 9 a (ratio G k K) ≤
    ∑ K ∈ ind G (k + 1), ∑ y ∈ univ.filter (fun y => Flag G K y),
      ∑ _x ∈ (sel G K y).filter (fun x => Sm G x),
        ratio G k K * Gam 9 a (ratio G k K - 10 / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set A : Finset (Σ _ : Finset V, Σ _ : V, V) := (ind G (k + 1)).sigma fun K =>
    (K.filter (fun x => ¬ (multi G K x).Nonempty ∧ Sp G x ∧
      (sel G K (zP x)).card = 0)).sigma fun x => K.erase x with hAd
  set R : Finset (Σ _ : Finset V, Σ _ : V, V) := (ind G (k + 1)).sigma fun K =>
    (univ.filter (fun y => Flag G K y)).sigma fun y => (sel G K y).filter (fun x => Sm G x) with hR
  let key : (Σ _ : Finset V, Σ _ : V, V) → (Σ _ : Finset V, Σ _ : V, V) := fun q =>
    ⟨repl q.1 {q.2.2} {zP q.2.1}, yP q.2.1, q.2.1⟩
  have fact : ∀ q ∈ A, q.1 ∈ ind G (k + 1) ∧ q.2.1 ∈ q.1 ∧ Sp G q.2.1 ∧
      sel G q.1 (zP q.2.1) = ∅ ∧ sel G q.1 (yP q.2.1) = {q.2.1} ∧ q.2.2 ∈ q.1 ∧ q.2.2 ≠ q.2.1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    obtain ⟨h2, h6⟩ := mem_sigma.1 h2
    obtain ⟨h2, h3, h4, h5⟩ := mem_filter.1 h2
    obtain ⟨h7, h8⟩ := mem_erase.1 h6
    exact ⟨h1, h2, h4, card_eq_zero.1 h5, sole h2 h3 (hP _ h4).1, h8, h7⟩
  have mo : ∀ q ∈ A, (∀ w ∈ ({zP q.2.1} : Finset V), w ∉ q.1) ∧ ({q.2.2} : Finset V) ⊆ q.1 ∧
      repl q.1 {q.2.2} {zP q.2.1} ∈ ind G (k + 1) ∧
      sel G (repl q.1 {q.2.2} {zP q.2.1}) (yP q.2.1) = {q.2.1, zP q.2.1} ∧
      q.2.2 ∈ FreeVolume.avail G (repl q.1 {q.2.2} {zP q.2.1}) := by
    intro q hq
    obtain ⟨a, h1, h3, h4, h5, h6, h7⟩ := fact q hq
    obtain ⟨p1, p2, p3, p4⟩ := hP _ h3
    have hz : zP q.2.1 ∉ q.1 := fun h => by
      have : zP q.2.1 ∈ sel G q.1 (yP q.2.1) := mem_sel.2 ⟨h, p2⟩
      rw [h5, mem_singleton] at this; exact p4 this.symm
    refine ⟨fun w hw => by rw [mem_singleton.1 hw]; exact hz, singleton_subset_iff.2 h6,
      repl_mem a (singleton_subset_iff.2 h6)
      (fun w hw => by rw [mem_singleton.1 hw]; exact hz)
      (fun w hw => by rw [mem_singleton.1 hw, h4]; exact empty_subset _) (fun b hb d hd => by
        rw [mem_singleton.1 hb, mem_singleton.1 hd]; exact G.irrefl) (by simp),
      sel_repl_one h5 (fun h => h7 (mem_singleton.1 h).symm) p2, ?_⟩
    rw [mem_avail, disjoint_left]
    intro b hb hbj
    rcases mem_union.1 hb with hb | hb
    · obtain ⟨hb, hb'⟩ := mem_sdiff.1 hb
      rcases mem_nb.1 hbj with rfl | h
      · exact hb' (by simp)
      · exact (mem_ind.1 a).1 _ h6 b hb h
    · rw [mem_singleton.1 hb] at hbj
      rcases mem_nb.1 hbj with e | h
      · exact hz (e ▸ h6)
      · have : q.2.2 ∈ sel G q.1 (zP q.2.1) := mem_sel.2 ⟨h6, h.symm⟩
        rw [h4] at this; exact absurd this (notMem_empty _)
  have main := charge A R key ?_ (fun q => Gam 9 a (ratio G k q.1) / k)
    (fun r => (FreeVolume.avail G r.1).card) (fun r => Gam 9 a (ratio G k r.1 - 10 / k) / k) ?_ ?_ ?_
  · rw [hAd, hR, sum_sigma, sum_sigma] at main
    refine le_trans (le_of_eq ?_) (main.trans (le_of_eq ?_))
    · refine sum_congr rfl fun K hK => ?_
      rw [sum_sigma]
      refine sum_congr rfl fun x hx => ?_
      change _ = ∑ _j ∈ K.erase x, Gam 9 a (ratio G k K) / k
      rw [sum_const, card_erase_of_mem (mem_filter.1 hx).1, (mem_ind.1 hK).2, nsmul_eq_mul,
        Nat.add_sub_cancel]
      field_simp
    · refine sum_congr rfl fun K _ => ?_
      rw [sum_sigma]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      change ((FreeVolume.avail G K).card : ℝ) * (Gam 9 a (ratio G k K - 10 / k) / k) = _
      rw [card_avail k (by omega)]
      field_simp
  · intro q hq
    obtain ⟨a, h1, h3, h4, h5, h6, h7⟩ := fact q hq
    obtain ⟨p1, p2, p3, p4⟩ := hP _ h3
    obtain ⟨m1, m2, m3, m4, m5⟩ := mo q hq
    refine mem_sigma.2 ⟨m3, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨?_, h3.2⟩⟩⟩
    · change Flag G (repl q.1 {q.2.2} {zP q.2.1}) (yP q.2.1)
      unfold Flag
      rw [m4]
      exact ⟨card_pair p4, q.2.1, by simp, h3.2.lt p1 p2 p3 p4⟩
    · change q.2.1 ∈ sel G (repl q.1 {q.2.2} {zP q.2.1}) (yP q.2.1)
      rw [m4]; simp
  · intro r _
    have := Gam_nonneg (b := 9) (a := a) (one_lt_ratio (G := G) hk (n := 1) (by omega) r.1)
    norm_num at this
    positivity
  · intro q hq
    have := ratio_lost' hD (k := k) (repl_lost (I := q.1) (U := {q.2.2})
      (W := {zP q.2.1})) (n := 1) (card_singleton _).le
    have g := Gam_anti (b := 9) ha (one_lt_ratio (G := G) hk (by omega) _) this
    norm_num at g
    exact div_le_div_of_nonneg_right g hk0.le
  · intro r hr Q hQ hQr
    apply card_le_card_of_injOn (fun q => q.2.2)
    · intro q hq
      obtain rfl := hQr q hq
      exact mem_coe.2 (mo q (hQ hq)).2.2.2.2
    · intro q hq q' hq' heq
      obtain ⟨m1, m2, _⟩ := mo q (hQ hq)
      obtain ⟨m1', m2', _⟩ := mo q' (hQ hq')
      have kk : key q = key q' := (hQr q hq).trans (hQr q' hq').symm
      obtain ⟨K, x, j⟩ := q
      obtain ⟨K', x', j'⟩ := q'
      simp only [key, Sigma.mk.injEq, heq_eq_eq] at kk heq m1 m2 m1' m2'
      obtain ⟨k1, _, rfl⟩ := kk
      subst heq
      have u := repl_undo m2 m1
      rw [k1, repl_undo m2' m1'] at u
      subst u
      rfl

end

/-- **The charges.** -/
theorem route (hD : ∀ v, cd G v ≤ 10) {a : ℕ} (ha : a ≤ 10) {k : ℕ} (hk : 100 ≤ k) :
    ∑ K ∈ ind G (k + 1), ∑ x ∈ K.filter (OnPath G), Gam (lv G K x) a (ratio G k K) ≤
      ∑ K ∈ ind G (k + 1), ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G K z).card), dm G a k K z := by
  have e1 : ∀ x, ∃ y z, Sp G x → G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z ∧ x ≠ z := by
    intro x
    by_cases h : Sp G x
    · obtain ⟨y, z, h'⟩ := exists_path h
      exact ⟨y, z, fun _ => h'⟩
    · exact ⟨x, x, fun h' => absurd h' h⟩
  have e2 : ∀ x, ∃ v w, ¬ Sm G x → G.Adj x v ∧ G.Adj x w ∧ v ≠ w ∧ ¬ G.Adj v w := by
    intro x
    by_cases h : Sm G x
    · exact ⟨x, x, fun h' => absurd h h'⟩
    · have h' := h
      unfold Sm at h'
      push Not at h'
      obtain ⟨v, hv, w, hw, h1, h2⟩ := h'
      exact ⟨v, w, fun _ => ⟨mem_nbo.1 hv, mem_nbo.1 hw, h1, h2⟩⟩
  choose yP zP hP using e1
  choose vP wP hW using e2
  have c1 := direct_charge (a := a) (k := k) yP zP hP
  have c2 := wide_charge hD ha hk vP wP hW
  have c3 := near_charge hD ha hk yP zP hP
  have c4 := far_charge hD ha hk yP zP hP
  have left : ∀ K ∈ ind G (k + 1), ∑ x ∈ K.filter (OnPath G), Gam (lv G K x) a (ratio G k K) ≤
      (∑ _x ∈ K.filter (fun x => (multi G K x).Nonempty ∨
        Sp G x ∧ 2 ≤ (sel G K (zP x)).card), Gam 9 a (ratio G k K)) +
      (∑ _x ∈ K.filter (fun x => ¬ (multi G K x).Nonempty ∧ ¬ Sm G x), Gam 10 a (ratio G k K)) +
      (∑ _x ∈ K.filter (fun x => ¬ (multi G K x).Nonempty ∧ Sp G x ∧
        (sel G K (zP x)).card = 1), Gam 9 a (ratio G k K)) +
      ∑ _x ∈ K.filter (fun x => ¬ (multi G K x).Nonempty ∧ Sp G x ∧
        (sel G K (zP x)).card = 0), Gam 9 a (ratio G k K) := by
    intro K _
    have g9 := gg0 (G := G) 9 a k K
    have g10 := gg0 (G := G) 10 a k K
    have u0 := ratio_nonneg (G := G) k K
    simp only [sum_filter]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have i0 (P : Prop) [Decidable P] : 0 ≤ if P then Gam 9 a (ratio G k K) else 0 := by
      split_ifs; exacts [g9, le_rfl]
    have i2 : 0 ≤ if ¬ (multi G K x).Nonempty ∧ ¬ Sm G x then Gam 10 a (ratio G k K) else 0 := by
      split_ifs; exacts [g10, le_rfl]
    have i1 := i0 ((multi G K x).Nonempty ∨ Sp G x ∧ 2 ≤ (sel G K (zP x)).card)
    have i3 := i0 (¬ (multi G K x).Nonempty ∧ Sp G x ∧ (sel G K (zP x)).card = 1)
    have i4 := i0 (¬ (multi G K x).Nonempty ∧ Sp G x ∧ (sel G K (zP x)).card = 0)
    by_cases hx : OnPath G x
    swap
    · rw [ite_eq_right hx]; linarith
    rw [ite_eq_left hx]
    have low : pc G K x ≤ 8 → Gam (lv G K x) a (ratio G k K) = Gam 9 a (ratio G k K) := fun h => by
      unfold lv; rw [ite_eq_right (by omega)]
    have up : Gam (lv G K x) a (ratio G k K) ≤ Gam 10 a (ratio G k K) :=
      Gam_mono (by unfold lv; split_ifs <;> omega) ha (by linarith)
    by_cases hm : (multi G K x).Nonempty
    · have : pc G K x ≤ 8 := by
        obtain ⟨z, hz⟩ := hm
        obtain ⟨hz1, hz2⟩ := mem_multi.1 hz
        have : priv G K x ⊆ (nbo G x).erase z := fun b hb => mem_erase.2 ⟨fun e => by
          rw [e, mem_priv] at hb; rw [hb, card_singleton] at hz2; omega,
          mem_nbo.2 (priv_adj hb).2.symm⟩
        have h1 := card_le_card this
        rw [card_erase_of_mem (mem_nbo.2 hz1)] at h1
        have h2 := cd_eq (G := G) x
        have h3 := hD x
        have h4 : pc G K x = (priv G K x).card := rfl
        omega
      rw [low this, ite_eq_left (Or.inl hm)]; linarith
    by_cases hs : Sm G x
    · have sp : Sp G x := ⟨hx, hs⟩
      have : pc G K x ≤ 8 := by
        obtain ⟨p1, p2, p3, p4⟩ := hP x sp
        have h1 := hs.lt p1 p2 p3 p4
        have h2 := hD (yP x)
        have h3 := pc_lt (G := G) K x
        omega
      rw [low this]
      rcases (by omega : 2 ≤ (sel G K (zP x)).card ∨ (sel G K (zP x)).card = 1 ∨
          (sel G K (zP x)).card = 0) with h | h | h
      · rw [ite_eq_left (Or.inr ⟨sp, h⟩)]; linarith
      · rw [ite_eq_left (⟨hm, sp, h⟩ : ¬ (multi G K x).Nonempty ∧ Sp G x ∧
          (sel G K (zP x)).card = 1)]; linarith
      · rw [ite_eq_left (⟨hm, sp, h⟩ : ¬ (multi G K x).Nonempty ∧ Sp G x ∧
          (sel G K (zP x)).card = 0)]; linarith
    · rw [ite_eq_left (⟨hm, hs⟩ : ¬ (multi G K x).Nonempty ∧ ¬ Sm G x)]; linarith
  have right : ∀ K ∈ ind G (k + 1),
      (∑ z ∈ univ.filter (fun z => 2 ≤ (sel G K z).card),
        ((cd G z - 1 : ℕ) : ℝ) * Gam 9 a (ratio G k K)) +
      (∑ _z ∈ univ.filter (fun z => (sel G K z).card = 2),
        ratio G k K * Gam 10 a (ratio G k K - 20 / k)) +
      (∑ y ∈ univ.filter (fun y => Flag G K y),
        ∑ _x ∈ (sel G K y).filter (fun x => Sm G x ∧ ∃ w ∈ sel G K y, ¬ Sm G w),
          ((8 : ℕ) : ℝ) * Gam 9 a (ratio G k K - 10 / k)) +
      (∑ y ∈ univ.filter (fun y => Flag G K y), ∑ _x ∈ (sel G K y).filter (fun x => Sm G x),
        ratio G k K * Gam 9 a (ratio G k K - 10 / k)) ≤
      ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G K z).card), dm G a k K z := by
    intro K _
    have g1 : 0 ≤ Gam 9 a (ratio G k K - 10 / k) := by
      have := Gam_nonneg (b := 9) (a := a) (one_lt_ratio (G := G) hk (n := 1) (by omega) K)
      norm_num at this
      exact this
    have u0 := ratio_nonneg (G := G) k K
    have f1 : univ.filter (fun z => 2 ≤ (sel G K z).card ∧ (sel G K z).card = 2) =
        univ.filter (fun z => (sel G K z).card = 2) :=
      filter_congr fun z _ => ⟨fun h => h.2, fun h => ⟨h.ge, h⟩⟩
    have f2 : univ.filter (fun z => 2 ≤ (sel G K z).card ∧ Flag G K z) =
        univ.filter (fun z => Flag G K z) :=
      filter_congr fun z _ => ⟨fun h => h.2, fun h => ⟨h.1.ge, h⟩⟩
    have R : ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G K z).card), dm G a k K z =
        (∑ z ∈ univ.filter (fun z => 2 ≤ (sel G K z).card),
          ((cd G z - 1 : ℕ) : ℝ) * Gam 9 a (ratio G k K)) +
        (∑ _z ∈ univ.filter (fun z => (sel G K z).card = 2),
          ratio G k K * Gam 10 a (ratio G k K - 20 / k)) +
        ∑ _y ∈ univ.filter (fun y => Flag G K y),
          max (8 + ratio G k K) (2 * ratio G k K) * Gam 9 a (ratio G k K - 10 / k) := by
      rw [← f1, ← f2, ← filter_filter, ← filter_filter, sum_filter (p := fun z =>
        (sel G K z).card = 2), sum_filter (p := fun z => Flag G K z), ← sum_add_distrib,
        ← sum_add_distrib]
      rfl
    rw [R, add_assoc _ (∑ y ∈ univ.filter (fun y => Flag G K y), _), ← sum_add_distrib]
    refine add_le_add le_rfl (sum_le_sum fun y hy => ?_)
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (mem_filter.1 hy).2.1
    rw [he]
    have M1 := mul_le_mul_of_nonneg_right (le_max_left (8 + ratio G k K) (2 * ratio G k K)) g1
    have M2 := mul_le_mul_of_nonneg_right (le_max_right (8 + ratio G k K) (2 * ratio G k K)) g1
    have M3 := mul_nonneg u0 g1
    by_cases ha : Sm G a <;> by_cases hb : Sm G b <;>
      simp only [sum_filter, sum_pair hab, mem_insert, mem_singleton, exists_eq_or_imp,
        exists_eq_left, ha, hb, not_true, not_false_iff, or_true, true_or, or_false, and_true,
        and_false, true_and, false_and, ite_true, ite_false] <;> push_cast <;> linarith
  have l := sum_le_sum left
  have r := sum_le_sum right
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at l r
  linarith

end FixedSize.Nine
