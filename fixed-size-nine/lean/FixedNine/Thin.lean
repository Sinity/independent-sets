import FixedNine.Walk
import FixedNine.Stars
import FixedNine.Data
import FixedSize.Overlap

/-!
# Labels and thinning

Pair labels have two selected neighbours and closed degree three to six. Their weights exceed what
independent conflict decisions would give, at the price of correlations that the two-way decoding
absorbs.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Nine

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Vertices whose only selected neighbour is `x`. -/
def priv (I : Finset V) (x : V) : Finset V := univ.filter fun y => sel G I y = {x}

def pc (I : Finset V) (x : V) : ℕ := (priv G I x).card

/-- Private neighbours of `x` adjacent to `z`. -/
def ov (I : Finset V) (z x : V) : ℕ := (priv G I x ∩ nbo G z).card

/-- Neighbours of `v` with several selected neighbours. -/
def multi (I : Finset V) (v : V) : Finset V := (nbo G v).filter fun y => 2 ≤ (sel G I y).card

/-- Neighbours of `z` that are not selected. -/
def spare (I : Finset V) (z : V) : Finset V := nbo G z \ sel G I z

def pairL (I : Finset V) : Finset V := univ.filter fun z =>
  (sel G I z).card = 2 ∧ ∀ x ∈ sel G I z, mm (cd G z) ≤ cd G x

def Special (I : Finset V) (z : V) : Prop := cd G z = 4 ∧ (sel G I z).card = 2 ∧
  ∃ u v, spare G I z = {u} ∧ sel G I u = {v} ∧ v ∉ sel G I z ∧ 9 ≤ cd G v ∧ (multi G I v).card ≤ 1

/-- Weight of a pair label in units of `1 / 1000`. -/
def pw (I : Finset V) (z : V) : ℕ := if Special G I z then 1000 else
  wt (cd G z) (∑ x ∈ sel G I z, ov G I z x) (∏ x ∈ sel G I z, (cd G z - 2 - ov G I z x))

/-- Pairs of ends that a decoder has to consider at `z`. -/
def opts (J : Finset V) (z : V) : Finset (Finset V) := (powersetCard 2 (nbo G z)).filter fun T =>
  ∀ a ∈ T, mm (cd G z) ≤ cd G a ∧ (∀ h ∈ sel G J a, cd G h ≤ 6) ∧ ∀ b ∈ T, ¬ G.Adj a b

/-- Weight of a circuit, from the numbers of possible ends in the output. -/
def cw (I C : Finset V) : ℝ :=
  Real.sqrt (∏ z ∈ C, ∏ a ∈ sel G I z, (1 / dg (opts G (exch G I C)) z a : ℝ))

variable {G}

theorem mem_priv {I : Finset V} {x y : V} : y ∈ priv G I x ↔ sel G I y = {x} := by simp [priv]

theorem mem_multi {I : Finset V} {v y : V} : y ∈ multi G I v ↔ G.Adj v y ∧ 2 ≤ (sel G I y).card := by
  simp [multi, mem_nbo]

theorem mem_pairL {I : Finset V} {z : V} : z ∈ pairL G I ↔
    (sel G I z).card = 2 ∧ ∀ x ∈ sel G I z, mm (cd G z) ≤ cd G x := by simp [pairL]

theorem mm_big {j : ℕ} (h : mm j ≤ 10) : 3 ≤ j ∧ j ≤ 6 := by
  by_contra hn
  have : mm j = 100 := by
    unfold mm; split <;> first | rfl | (exfalso; omega)
  omega

theorem mem_opts {J : Finset V} {z : V} {T : Finset V} : T ∈ opts G J z ↔ T ⊆ nbo G z ∧ T.card = 2 ∧
    ∀ a ∈ T, mm (cd G z) ≤ cd G a ∧ (∀ h ∈ sel G J a, cd G h ≤ 6) ∧ ∀ b ∈ T, ¬ G.Adj a b := by
  simp only [opts, mem_filter, mem_powersetCard, and_assoc]

theorem priv_adj {I : Finset V} {x y : V} (h : y ∈ priv G I x) : x ∈ I ∧ G.Adj y x :=
  mem_sel.1 (by rw [mem_priv.1 h]; simp)

theorem sel_sub (I : Finset V) (z : V) : sel G I z ⊆ nbo G z := inter_subset_right

theorem card_spare (I : Finset V) (z : V) :
    (spare G I z).card + (sel G I z).card + 1 = cd G z := by
  rw [cd_eq, spare, card_sdiff_of_subset (sel_sub I z)]
  have := card_le_card (sel_sub (G := G) I z)
  omega

/-- Vertices of `Z` cannot be the other end. -/
theorem dg_le {J : Finset V} {z x : V} (hx : x ∈ nbo G z) {Z : Finset V} (hZ : Z ⊆ nbo G z)
    (hxZ : x ∉ Z) (bad : ∀ b ∈ Z, G.Adj x b ∨ cd G b < mm (cd G z) ∨ ∃ h ∈ sel G J b, 6 < cd G h) :
    dg (opts G J) z x + Z.card + 2 ≤ cd G z := by
  have h1 : dg (opts G J) z x ≤ (powersetCard 1 ((nbo G z).erase x \ Z)).card := by
    unfold dg
    apply card_le_card_of_injOn (fun T => T.erase x)
    · intro T hT
      obtain ⟨hT, hxT⟩ := mem_filter.1 (mem_coe.1 hT)
      obtain ⟨h1, h2, h3⟩ := mem_opts.1 hT
      refine mem_coe.2 (mem_powersetCard.2 ⟨fun b hb => ?_, by rw [card_erase_of_mem hxT, h2]⟩)
      obtain ⟨hbx, hbT⟩ := mem_erase.1 hb
      refine mem_sdiff.2 ⟨mem_erase.2 ⟨hbx, h1 hbT⟩, fun hbZ => ?_⟩
      rcases bad b hbZ with h | h | ⟨a, ha, h⟩
      · exact (h3 x hxT).2.2 b hbT h
      · have := (h3 b hbT).1; omega
      · have := (h3 b hbT).2.1 a ha; omega
    · intro T hT T' hT' h
      have h1 := (mem_filter.1 (mem_coe.1 hT)).2
      have h2 := (mem_filter.1 (mem_coe.1 hT')).2
      rw [← insert_erase h1, ← insert_erase h2]
      exact congrArg (insert x) h
  have hs : Z ⊆ (nbo G z).erase x := fun b hb => mem_erase.2 ⟨fun e => hxZ (e ▸ hb), hZ hb⟩
  rw [card_powersetCard, Nat.choose_one_right, card_sdiff_of_subset hs, card_erase_of_mem hx] at h1
  have h2 := card_le_card hs
  rw [card_erase_of_mem hx] at h2
  have h3 := cd_eq (G := G) z
  have h4 := card_pos.2 ⟨x, hx⟩
  omega

section circuit

variable {k : ℕ} {I S : Finset V} (hI : I ∈ ind G k) (hD : ∀ v, cd G v ≤ 10) (hS : S ⊆ pairL G I)
include hI hS

omit hI in
theorem pair_card {z : V} (hz : z ∈ S) : (sel G I z).card = 2 := (mem_pairL.1 (hS hz)).1

theorem pair_notMem {z : V} (hz : z ∈ S) : z ∉ I :=
  notMem_of_sel hI (card_pos.1 (by rw [pair_card hS hz]; omega))

include hD

omit hI in
theorem pair_cd {z : V} (hz : z ∈ S) : 3 ≤ cd G z ∧ cd G z ≤ 6 := by
  obtain ⟨h2, h⟩ := mem_pairL.1 (hS hz)
  obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (sel G I z).card)
  exact mm_big ((h x hx).trans (hD x))

/-- Conflicts and private neighbours are different spare neighbours. -/
theorem spare_count {z x y : V} (hz : z ∈ S) (hxy : x ≠ y) :
    ov G I z x + ov G I z y + (S.filter (G.Adj z)).card + 3 ≤ cd G z := by
  have h1 : (priv G I x ∩ nbo G z) ∪ (priv G I y ∩ nbo G z) ∪ S.filter (G.Adj z) ⊆ spare G I z := by
    intro b hb
    have key : b ∈ nbo G z ∧ b ∉ I := by
      rcases mem_union.1 hb with hb | hb
      · rcases mem_union.1 hb with hb | hb <;> obtain ⟨h1, h2⟩ := mem_inter.1 hb
        · exact ⟨h2, notMem_of_sel hI ⟨x, by rw [mem_priv.1 h1]; simp⟩⟩
        · exact ⟨h2, notMem_of_sel hI ⟨y, by rw [mem_priv.1 h1]; simp⟩⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 hb
        exact ⟨mem_nbo.2 h2, pair_notMem hI hS h1⟩
    exact mem_sdiff.2 ⟨key.1, fun h => key.2 (mem_sel.1 h).1⟩
  have d1 : Disjoint (priv G I x ∩ nbo G z) (priv G I y ∩ nbo G z) := by
    rw [disjoint_left]
    intro b hb hb'
    have e := (mem_priv.1 (mem_inter.1 hb).1).symm.trans (mem_priv.1 (mem_inter.1 hb').1)
    exact hxy (singleton_injective e)
  have d2 : Disjoint ((priv G I x ∩ nbo G z) ∪ (priv G I y ∩ nbo G z)) (S.filter (G.Adj z)) := by
    rw [disjoint_left]
    intro b hb hb'
    have h2 := pair_card hS (mem_filter.1 hb').1
    rcases mem_union.1 hb with hb | hb <;> rw [mem_priv.1 (mem_inter.1 hb).1, card_singleton] at h2 <;>
      omega
  have h2 := card_le_card h1
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at h2
  have h3 := card_spare (G := G) I z
  rw [pair_card hS hz] at h3
  unfold ov
  omega

omit hD in
theorem special_free {z : V} (hz : z ∈ S) (h : Special G I z) : S.filter (G.Adj z) = ∅ := by
  obtain ⟨_, _, u, v, h1, h2, _⟩ := h
  rw [filter_eq_empty_iff]
  intro y hy hzy
  have : y ∈ spare G I z := mem_sdiff.2 ⟨mem_nbo.2 hzy, fun h => pair_notMem hI hS hy (mem_sel.1 h).1⟩
  rw [h1, mem_singleton] at this
  have h3 := pair_card hS hy
  rw [this, h2, card_singleton] at h3
  omega

theorem pw_conf {z : V} (hz : z ∈ S)
    (hf : ¬ (cd G z = 5 ∧ (S.filter (G.Adj z)).card = 2)) :
    pw G I z * 2 ^ (S.filter (G.Adj z)).card ≤ 1000 := by
  unfold pw
  split_ifs with h
  · rw [special_free hI hS hz h]; simp
  · obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 (pair_card hS hz)
    have h1 := spare_count hI hD hS hz hxy
    have h2 := pair_cd hD hS hz
    rw [he, sum_pair hxy, prod_pair hxy]
    exact (wt_check _ (mem_Icc.2 h2) _ (mem_range.2 (by omega)) _ (mem_range.2 (by omega))
      (by omega)).2.2 _ (mem_range.2 (by omega)) (by omega) hf

theorem pw_full {z : V} (hz : z ∈ S) (h5 : cd G z = 5) (h2 : (S.filter (G.Adj z)).card = 2) :
    pw G I z = 270 := by
  unfold pw
  rw [ite_eq_right fun h => by have := h.1; omega]
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 (pair_card hS hz)
  have h1 := spare_count hI hD hS hz hxy
  rw [he, sum_pair hxy, prod_pair hxy, show ov G I z x = 0 by omega, show ov G I z y = 0 by omega, h5]
  rfl

/-- At a removed vertex the output shows only labels. -/
theorem out_cd {C : Finset V} (hC : C ⊆ S) {x : V} (hx : x ∈ cover (sel G I) C) :
    ∀ h ∈ sel G (exch G I C) x, 3 ≤ cd G h ∧ cd G h ≤ 6 := by
  intro h hh
  rw [sel_exch hI hx] at hh
  exact pair_cd hD hS (hC (mem_filter.1 hh).1)

theorem sel_opts {C : Finset V} (hC : C ⊆ S) {z : V} (hz : z ∈ C) :
    sel G I z ∈ opts G (exch G I C) z := by
  obtain ⟨h1, h2⟩ := mem_pairL.1 (hS (hC hz))
  refine mem_opts.2 ⟨sel_sub I z, h1, fun a ha => ⟨h2 a ha, fun h hh => ?_, fun b hb => ?_⟩⟩
  · exact (out_cd hI hD hS hC (mem_cover.2 ⟨z, hz, ha⟩) h hh).2
  · exact (mem_ind.1 hI).1 a (mem_sel.1 ha).1 b (mem_sel.1 hb).1

/-- The local inequality between a (squared) thinning weight and the inverse probabilities. -/
theorem local_weight {C : Finset V} (hC : C ⊆ S) (hCc : IsCircuit (sel G I) C)
    {z : V} (hz : z ∈ C) (ch : Prop)
    (hch : ch → ∃ c ∈ S, G.Adj z c ∧ cd G c = 5) (a : ℝ) (ha0 : 0 ≤ a)
    (ha : a ≤ pw G I z / 1000 ∨ (cd G z = 5 ∧ (S.filter (G.Adj z)).card = 2 ∧ a ≤ 1 / 2)) :
    a ^ 2 * (if ch then 2 else 1) ≤
      ∏ x ∈ sel G I z, (1 / dg (opts G (exch G I C)) z x : ℝ) := by
  set J := exch G I C with hJ
  have hzS := hC hz
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 (pair_card hS hzS)
  have hxs : x ∈ sel G I z := by rw [he]; simp
  have hys : y ∈ sel G I z := by rw [he]; simp
  have hT := sel_opts hI hD hS hC hz
  have pos (b : V) (hb : b ∈ sel G I z) : 1 ≤ dg (opts G J) z b :=
    card_pos.2 ⟨_, mem_filter.2 ⟨hT, hb⟩⟩
  have hcount := spare_count hI hD hS hzS hxy
  have hcd := pair_cd hD hS hzS
  have h2 := pair_card hS hzS
  have hsp := card_spare (G := G) I z
  have spI (b : V) (hb : b ∈ sel G I z) (Z : Finset V) (hZ : Z ⊆ spare G I z) : b ∉ Z := fun h =>
    (mem_sdiff.1 (hZ h)).2 hb
  have spN : spare G I z ⊆ nbo G z := sdiff_subset
  -- bounds for the number of possible ends
  have gen (b : V) (hb : b ∈ sel G I z) : dg (opts G J) z b + ov G I z b + 2 ≤ cd G z := by
    refine dg_le (sel_sub I z hb) inter_subset_right (fun h => ?_) (fun c hc => ?_)
    · have := (mem_priv.1 (mem_inter.1 h).1)
      rw [sel_empty_of_mem hI (mem_sel.1 hb).1] at this
      exact (singleton_nonempty b).ne_empty this.symm
    · exact Or.inl (priv_adj (mem_inter.1 hc).1).2.symm
  have chg (hc : ch) (b : V) (hb : b ∈ sel G I z) :
      dg (opts G J) z b + ov G I z b + 3 ≤ cd G z ∧
        1 ≤ (S.filter (G.Adj z)).card := by
    obtain ⟨c, hcS, hzc, hc5⟩ := hch hc
    have hf : c ∈ S.filter (G.Adj z) := mem_filter.2 ⟨hcS, hzc⟩
    have h1 := card_pos.2 ⟨c, hf⟩
    refine ⟨?_, h1⟩
    have hnp : c ∉ priv G I b ∩ nbo G z := fun h => by
      have := pair_card hS hcS
      rw [mem_priv.1 (mem_inter.1 h).1, card_singleton] at this
      omega
    have := dg_le (G := G) (J := J) (z := z) (x := b) (Z := insert c (priv G I b ∩ nbo G z))
      (sel_sub I z hb) (insert_subset (mem_nbo.2 hzc) inter_subset_right) (fun h => ?_)
      (fun d hd => ?_)
    · rw [card_insert_of_notMem hnp] at this
      unfold ov; omega
    · rcases mem_insert.1 h with rfl | h
      · exact pair_notMem hI hS hcS (mem_sel.1 hb).1
      · have := (mem_priv.1 (mem_inter.1 h).1)
        rw [sel_empty_of_mem hI (mem_sel.1 hb).1] at this
        exact (singleton_nonempty b).ne_empty this.symm
    · rcases mem_insert.1 hd with rfl | hd
      · right; left
        have : cd G z = 4 ∨ cd G z = 5 ∨ cd G z = 6 := by omega
        rw [hc5]
        rcases this with h | h | h <;> rw [h] <;> decide
      · exact Or.inl (priv_adj (mem_inter.1 hd).1).2.symm
  have fin (A : ℝ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (h : A * (m * n) ≤ 1) :
      A ≤ 1 / (m : ℝ) * (1 / n) := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [one_div_mul_one_div, le_div_iff₀ (by positivity)]
    exact h
  rw [he, prod_pair hxy]
  refine fin _ _ _ (pos x hxs) (pos y hys) ?_
  set m := dg (opts G J) z x with hm
  set n := dg (opts G J) z y with hn
  have one (h1 : m ≤ 1) (h2 : n ≤ 1) : ((m : ℝ) * n) ≤ 1 := by
    have h1' : (m : ℝ) ≤ 1 := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ 1 := by exact_mod_cast h2
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have small (h1 : m ≤ 1) (h2 : n ≤ 1) (A : ℝ) (hA : 0 ≤ A) (hA1 : A ≤ 1) : A * (m * n) ≤ 1 := by
    have := one h1 h2
    have h0 : (0 : ℝ) ≤ m * n := by positivity
    nlinarith
  by_cases hfull : cd G z = 5 ∧ (S.filter (G.Adj z)).card = 2
  · -- both spare neighbours are labels
    obtain ⟨h5, hc2⟩ := hfull
    have hZ : S.filter (G.Adj z) ⊆ spare G I z := fun b hb => mem_sdiff.2
      ⟨mem_nbo.2 (mem_filter.1 hb).2, fun h => pair_notMem hI hS (mem_filter.1 hb).1 (mem_sel.1 h).1⟩
    have bd (b : V) (hb : b ∈ sel G I z) : dg (opts G J) z b ≤ 1 := by
      have := dg_le (G := G) (J := J) (sel_sub I z hb) (hZ.trans spN) (spI b hb _ hZ) (fun d hd =>
        Or.inr (Or.inl (by
          have := pair_cd hD hS (mem_filter.1 hd).1
          rw [h5]; change cd G d < 7; omega)))
      omega
    refine small (bd x hxs) (bd y hys) _ (by split_ifs <;> positivity) ?_
    have : a ≤ 1 / 2 := by
      rcases ha with ha | ha
      · rw [pw_full hI hD hS hzS h5 hc2] at ha; norm_num at ha; linarith
      · exact ha.2.2
    split_ifs <;> nlinarith
  · have ha' : a ≤ pw G I z / 1000 := ha.resolve_right fun h => hfull ⟨h.1, h.2.1⟩
    by_cases hsp' : Special G I z
    · have hpw : pw G I z = 1000 := ite_eq_left hsp'
      have hfree := special_free hI hS hzS hsp'
      obtain ⟨h4, _, u, v, hu, hv, hvs, hv9, hvm⟩ := hsp'
      have hnch : ¬ ch := fun h => by
        have := (chg h x hxs).2
        rw [hfree, card_empty] at this; omega
      rw [ite_eq_right hnch, mul_one]
      have hvI : v ∈ I := (mem_sel.1 (by rw [hv]; simp : v ∈ sel G I u)).1
      have huv : G.Adj u v := (mem_sel.1 (by rw [hv]; simp : v ∈ sel G I u)).2
      -- the hit of the spare vertex survives
      have hvJ : v ∈ J := by
        refine mem_union_left _ (mem_sdiff.2 ⟨hvI, fun hcov => ?_⟩)
        have h2 := hCc.two_le_mult (fun w hw => (pair_card hS (hC hw)).ge) hcov
        have : C.filter (fun w => v ∈ sel G I w) ⊆ multi G I v := by
          intro w hw
          obtain ⟨hw, hvw⟩ := mem_filter.1 hw
          exact mem_multi.2 ⟨(mem_sel.1 hvw).2.symm, (pair_card hS (hC hw)).ge⟩
        have := card_le_card this
        omega
      have bd (b : V) (hb : b ∈ sel G I z) : dg (opts G J) z b ≤ 1 := by
        have := dg_le (G := G) (J := J) (sel_sub I z hb) spN (spI b hb _ Subset.rfl) (fun d hd => by
          rw [hu, mem_singleton] at hd
          subst hd
          exact Or.inr (Or.inr ⟨v, mem_sel.2 ⟨hvJ, huv⟩, by omega⟩))
        rw [hu, card_singleton] at this
        omega
      refine small (bd x hxs) (bd y hys) _ (by positivity) ?_
      rw [hpw] at ha'
      norm_num at ha'
      nlinarith
    · have hpw : pw G I z = wt (cd G z) (ov G I z x + ov G I z y)
          ((cd G z - 2 - ov G I z x) * (cd G z - 2 - ov G I z y)) := by
        unfold pw
        rw [ite_eq_right hsp', he, sum_pair hxy, prod_pair hxy]
      have ck := wt_check _ (mem_Icc.2 hcd) (ov G I z x) (mem_range.2 (by omega)) (ov G I z y)
        (mem_range.2 (by omega)) (by omega)
      rw [← hpw] at ck
      have ha2 : a ^ 2 ≤ (pw G I z : ℝ) ^ 2 / 1000000 := by
        have : a ^ 2 ≤ ((pw G I z : ℝ) / 1000) ^ 2 := pow_le_pow_left₀ ha0 ha' 2
        rw [div_pow] at this; norm_num at this; exact this
      have mn : (0 : ℝ) ≤ m * n := by positivity
      split_ifs with hc
      · have b1 := (chg hc x hxs).1
        have b2 := (chg hc y hys).1
        have b3 := (chg hc x hxs).2
        have hle : m * n ≤ (cd G z - 3 - ov G I z x) * (cd G z - 3 - ov G I z y) :=
          Nat.mul_le_mul (by omega) (by omega)
        have := (Nat.mul_le_mul_left (2 * pw G I z ^ 2) hle).trans (ck.2.1 (by omega))
        have : 2 * (pw G I z : ℝ) ^ 2 * (m * n) ≤ 1000000 := by exact_mod_cast this
        nlinarith
      · have hle : m * n ≤ (cd G z - 2 - ov G I z x) * (cd G z - 2 - ov G I z y) :=
          Nat.mul_le_mul (by have := gen x hxs; omega) (by have := gen y hys; omega)
        have := (Nat.mul_le_mul_left (pw G I z ^ 2) hle).trans ck.1
        have : (pw G I z : ℝ) ^ 2 * (m * n) ≤ 1000000 := by exact_mod_cast this
        nlinarith

/-- **Thinning.** Every family of pair labels has many conflict-free circuits, counted with the
decoding weight. -/
theorem pair_count : ∑ z ∈ S, (pw G I z : ℝ) / 1000 - (cover (sel G I) S).card ≤
    ∑ C ∈ freeCircuits (sel G I) G.Adj S, cw G I C := by
  set N : V → Finset V := fun z => S.filter (G.Adj z) with hN
  set F := S.filter (fun z => cd G z = 5 ∧ (N z).card = 2) with hF
  have mF {z} : z ∈ F ↔ z ∈ S ∧ cd G z = 5 ∧ (N z).card = 2 := mem_filter
  have N3 (z) (hz : z ∈ S) : (N z).card ≤ 3 := by
    obtain ⟨x, y, hxy, _⟩ := card_eq_two.1 (pair_card hS hz)
    have h1 := spare_count hI hD hS hz hxy
    have h2 := pair_cd hD hS hz
    change (S.filter (G.Adj z)).card ≤ 3
    omega
  -- colour the labels with two conflicts
  set rel : V → V → Prop := fun y z => G.Adj y z ∨ ∃ t ∈ S, G.Adj y t ∧ G.Adj z t with hrel
  obtain ⟨χ, hχ⟩ := exists_colouring rel
    (fun y z h => h.elim (fun h => Or.inl h.symm) (fun ⟨t, h1, h2, h3⟩ => Or.inr ⟨t, h1, h3, h2⟩)) 8 F
    (fun z hz => by
      obtain ⟨hzS, _, h2⟩ := mF.1 hz
      have hs : F.filter (fun y => y ≠ z ∧ rel z y) ⊆ N z ∪ (N z).biUnion N := by
        intro y hy
        obtain ⟨hy, _, h⟩ := mem_filter.1 hy
        have hyS := (mF.1 hy).1
        rcases h with h | ⟨t, ht, h1, h3⟩
        · exact mem_union_left _ (mem_filter.2 ⟨hyS, h⟩)
        · exact mem_union_right _ (mem_biUnion.2 ⟨t, mem_filter.2 ⟨ht, h1⟩,
            mem_filter.2 ⟨hyS, h3.symm⟩⟩)
      have h3 : ((N z).biUnion N).card ≤ (N z).card * 3 :=
        card_biUnion_le_card_mul _ _ _ fun t ht => N3 t (mem_filter.1 ht).1
      have := (card_le_card hs).trans (card_union_le _ _)
      refine le_trans (le_of_eq (by congr)) (this.trans (by omega)))
  set K : Fin 9 → Finset V := fun i => F.filter (fun z => χ z = i) with hK
  set a : Fin 9 → V → ℝ := fun i z =>
    if z ∈ F then (if χ z = i then 1 / 2 else 1 / 4) else pw G I z / 1000 with ha
  have mK {i z} : z ∈ K i ↔ z ∈ F ∧ χ z = i := mem_filter
  have a0 (i z) : 0 ≤ a i z := by simp only [ha]; split_ifs <;> positivity
  have sameK (i) (c c' : V) (hc : c ∈ K i) (hc' : c' ∈ K i) (h : rel c c') : c = c' := by
    by_contra hne
    exact hχ c (mK.1 hc).1 c' (mK.1 hc').1 hne h ((mK.1 hc).2.trans (mK.1 hc').2.symm)
  have star (i : Fin 9) : ∑ z ∈ S, a i z - (cover (sel G I) S).card ≤
      ∑ C ∈ freeCircuits (sel G I) G.Adj S, starWeight G.Adj S (K i) (a i) C := by
    refine star_circuits (fun _ _ h => h.symm) (fun z => G.irrefl) S (K i) (a i)
      ((filter_subset _ _).trans (filter_subset _ _)) (fun z _ => a0 i z) ?_ ?_ ?_
    · intro z hz hzK
      by_cases hzF : z ∈ F
      · have : χ z ≠ i := fun h => hzK (mK.2 ⟨hzF, h⟩)
        simp only [ha]
        rw [ite_eq_left hzF, ite_eq_right this, (mF.1 hzF).2.2]; norm_num
      · simp only [ha]
        rw [ite_eq_right hzF]
        have := pw_conf hI hD hS hz (fun h => hzF (mF.2 ⟨hz, h⟩))
        have : (pw G I z : ℝ) * 2 ^ (S.filter (G.Adj z)).card ≤ 1000 := by exact_mod_cast this
        rw [div_mul_eq_mul_div, div_le_one (by norm_num)]
        exact this
    · intro c hc
      obtain ⟨hcF, hci⟩ := mK.1 hc
      refine ⟨by simp only [ha]; rw [ite_eq_left hcF, ite_eq_left hci], (mF.1 hcF).2.2,
        fun y _ hcy hy => ?_⟩
      have := sameK i c y hc hy (Or.inl hcy)
      exact G.irrefl (this ▸ hcy)
    · intro c hc c' hc' hne y hy h h'
      exact hne (sameK i c c' hc hc' (Or.inr ⟨y, hy, h, h'⟩))
  -- compare the weights of one circuit
  have cmp (i : Fin 9) : ∀ C ∈ freeCircuits (sel G I) G.Adj S,
      starWeight G.Adj S (K i) (a i) C ≤ cw G I C := by
    intro C hC
    obtain ⟨hCS, hCc, _⟩ := mem_freeCircuits.1 hC
    apply Real.le_sqrt_of_sq_le
    set A := (K i).filter (fun c => N c ⊆ C) with hA
    set ch : V → Prop := fun z => z ∈ A.biUnion N with hch
    have hsub : A.biUnion N ⊆ C := biUnion_subset.2 fun c hc => (mem_filter.1 hc).2
    have hcard : (A.biUnion N).card = 2 * A.card := by
      rw [card_biUnion, sum_congr rfl (fun c hc => (mF.1 (mK.1 (mem_filter.1 hc).1).1).2.2),
        sum_const, smul_eq_mul, mul_comm]
      intro c hc c' hc' hne
      rw [Function.onFun, disjoint_left]
      intro y hy hy'
      exact hne (sameK i c c' (mem_filter.1 hc).1 (mem_filter.1 hc').1
        (Or.inr ⟨y, (mem_filter.1 hy).1, (mem_filter.1 hy).2, (mem_filter.1 hy').2⟩))
    have hpow : ((2 : ℝ) ^ A.card) ^ 2 = ∏ z ∈ C, (if ch z then 2 else 1) := by
      rw [prod_ite_mem, prod_const, inter_eq_right.2 hsub, hcard, ← pow_mul, mul_comm]
    unfold starWeight
    change ((∏ z ∈ C, a i z) * 2 ^ A.card) ^ 2 ≤ _
    rw [mul_pow, hpow, ← prod_pow, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun z _ => mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))
      fun z hz => ?_
    have lw := local_weight hI hD hS hCS hCc hz (ch z) ?_ (a i z) (a0 i z) ?_
    · convert lw using 3
    · intro h
      obtain ⟨c, hc, hzc⟩ := mem_biUnion.1 h
      have hcF := mF.1 (mK.1 (mem_filter.1 hc).1).1
      exact ⟨c, hcF.1, (mem_filter.1 hzc).2.symm, hcF.2.1⟩
    · by_cases hzF : z ∈ F
      · right
        refine ⟨(mF.1 hzF).2.1, (mF.1 hzF).2.2, ?_⟩
        simp only [ha]; rw [ite_eq_left hzF]; split_ifs <;> norm_num
      · left
        simp only [ha]; rw [ite_eq_right hzF]
  -- average
  have avg : 9 * ∑ z ∈ S, (pw G I z : ℝ) / 1000 ≤ ∑ i, ∑ z ∈ S, a i z := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun z hz => ?_
    by_cases hzF : z ∈ F
    · rw [pw_full hI hD hS hz (mF.1 hzF).2.1 (mF.1 hzF).2.2]
      have : ∑ i : Fin 9, a i z = ∑ i : Fin 9, ((1 / 4 : ℝ) + if χ z = i then 1 / 4 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [ha]; rw [ite_eq_left hzF]; split_ifs <;> norm_num
      rw [this, sum_add_distrib, sum_ite_eq]
      norm_num
    · have : ∑ i : Fin 9, a i z = ∑ _i : Fin 9, (pw G I z : ℝ) / 1000 :=
        sum_congr rfl fun i _ => by simp only [ha]; rw [ite_eq_right hzF]
      rw [this]; simp
  have tot := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 9))) =>
    (star i).trans (sum_le_sum (cmp i))
  rw [sum_sub_distrib, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul] at tot
  push_cast at tot
  linarith

end circuit

end FixedSize.Nine
