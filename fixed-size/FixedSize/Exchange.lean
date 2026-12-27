import FixedSize.Circuits
import FixedSize.Decode
import Conjectures.DaviesKangOccupancy.Basic

/-!
# Two kinds of exchanges between independent sets of the same size

`circuit_transfer` moves payments along conflict-free circuits of labels. `switch_transfer` does it
for exchanges of two vertices.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Independent sets with `k` vertices. -/
def ind (k : ℕ) : Finset (Finset V) := univ.filter (fun I => Indep G I ∧ I.card = k)

/-- Open neighbourhood. -/
def nbo (v : V) : Finset V := univ.filter (G.Adj v)

variable {G}

theorem mem_ind {k : ℕ} {I : Finset V} : I ∈ ind G k ↔ Indep G I ∧ I.card = k := by simp [ind]

theorem mem_nbo {v u : V} : u ∈ nbo G v ↔ G.Adj v u := by simp [nbo]

theorem mem_nbo_comm {v u : V} : u ∈ nbo G v ↔ v ∈ nbo G u := by
  rw [mem_nbo, mem_nbo, G.adj_comm]

theorem card_nb (v : V) : (nb G v).card = (nbo G v).card + 1 := by
  have : nb G v = insert v (nbo G v) := by ext u; simp [nb, nbo]
  rw [this, card_insert_of_notMem (by simp [nbo])]

variable (G)

/-- The selected neighbours of a label. -/
def sel (I : Finset V) (z : V) : Finset V := I ∩ nbo G z

/-- Replace the vertices covered by `C` by the labels in `C`. -/
def exch (I C : Finset V) : Finset V := (I \ cover (sel G I) C) ∪ C

variable {G}

theorem mem_sel {I : Finset V} {z x : V} : x ∈ sel G I z ↔ x ∈ I ∧ G.Adj z x := by
  simp [sel, mem_nbo]

theorem cover_sub (I C : Finset V) : cover (sel G I) C ⊆ I := by
  intro x hx
  obtain ⟨z, _, h⟩ := mem_cover.1 hx
  exact (mem_sel.1 h).1

section one

variable {k : ℕ} {I C : Finset V} (hI : I ∈ ind G k) (hC : IsCircuit (sel G I) C)
  (hf : Free G.Adj C) (hd : ∀ z ∈ C, z ∉ I) (h2 : ∀ z ∈ C, 2 ≤ (sel G I z).card)
include hI hC hf hd h2

theorem exch_mem : exch G I C ∈ ind G k := by
  obtain ⟨hi, hk⟩ := mem_ind.1 hI
  refine mem_ind.2 ⟨?_, ?_⟩
  · have aux : ∀ a ∈ I \ cover (sel G I) C, ∀ z ∈ C, ¬ G.Adj z a := fun a ha z hz haz =>
      (mem_sdiff.1 ha).2 (mem_cover.2 ⟨z, hz, mem_sel.2 ⟨(mem_sdiff.1 ha).1, haz⟩⟩)
    intro a ha b hb
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hi a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1
    · exact fun h => aux a ha b hb h.symm
    · exact aux b hb a ha
    · exact hf a ha b hb
  · have hdis : Disjoint (I \ cover (sel G I) C) C :=
      disjoint_left.2 fun a ha hc => hd a hc (mem_sdiff.1 ha).1
    rw [exch, card_union_of_disjoint hdis, card_sdiff_of_subset (cover_sub I C), hC.card_cover h2]
    have : C.card ≤ I.card := by
      rw [← hC.card_cover h2]; exact card_le_card (cover_sub I C)
    omega

omit hC hf hd h2 in
/-- The selected neighbours of a removed vertex in the output are its labels. -/
theorem sel_exch {x : V} (hx : x ∈ cover (sel G I) C) :
    sel G (exch G I C) x = C.filter (fun z => x ∈ sel G I z) := by
  have hxI := cover_sub I C hx
  ext z
  simp only [mem_sel, exch, mem_union, mem_sdiff, mem_filter]
  constructor
  · rintro ⟨h | h, ha⟩
    · exact absurd ha ((mem_ind.1 hI).1 x hxI z h.1)
    · exact ⟨h, hxI, ha.symm⟩
  · rintro ⟨h, _, ha⟩
    exact ⟨Or.inr h, ha.symm⟩

omit hI hC hf h2 in
theorem exch_undo : (exch G I C \ C) ∪ cover (sel G I) C = I := by
  ext a
  simp only [exch, mem_union, mem_sdiff]
  have := @cover_sub _ _ G I C a
  have := hd a
  tauto

omit hd in
theorem exch_config (opt : V → Finset (Finset V)) (ho : ∀ z ∈ C, sel G I z ∈ opt z) :
    Config (nbo G) (exch G I C) opt (cover (sel G I) C) C where
  sub := subset_union_right
  full a ha z hz haz := by
    have : z ∈ sel G (exch G I C) a := mem_sel.2 ⟨hz, (mem_nbo.1 haz).symm⟩
    rw [sel_exch hI ha] at this
    exact (mem_filter.1 this).1
  touch a ha := by
    obtain ⟨z, hz, h⟩ := mem_cover.1 ha
    exact ⟨z, hz, mem_nbo.2 (mem_sel.1 h).2⟩
  conn P hP hn hcl := by
    apply hC.connected h2 hP hn
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨z, hz, h⟩ := mem_cover.1 ha
    obtain ⟨y, hy, h'⟩ := mem_cover.1 hb
    obtain ⟨hyC, hyP⟩ := mem_sdiff.1 hy
    exact hyP (hcl a (cover_mono hP ha) ⟨z, hz, mem_nbo.2 (mem_sel.1 h).2⟩ y hyC
      (mem_nbo.2 (mem_sel.1 h').2))
  mem_opt z hz := by
    have : cover (sel G I) C ∩ nbo G z = sel G I z := by
      ext a
      simp only [mem_inter, sel]
      exact ⟨fun h => ⟨cover_sub I C h.1, h.2⟩, fun h =>
        ⟨mem_cover.2 ⟨z, hz, mem_inter.2 h⟩, h.2⟩⟩
    rw [this]
    exact ho z hz

end one

/-- Payments along conflict-free circuits. An independent `k`-set `I` with label set `L I` and price
`φ I` pays at least `φ I * (∑ w - |cover|)`. If `β J x` bounds the share `φ I / |C|` of every
exchange arriving at `(J, x)`, then `β` bounds everything received. -/
theorem circuit_transfer (k : ℕ) (L : Finset V → Finset V) (w : V → ℝ)
    (opt : V → Finset (Finset V)) (φ : Finset V → ℝ) (β : Finset V → V → ℝ)
    (hL : ∀ I ∈ ind G k, ∀ z ∈ L I, z ∉ I ∧ 2 ≤ (sel G I z).card)
    (hw0 : ∀ z, 0 ≤ w z)
    (hw1 : ∀ I ∈ ind G k, ∀ z ∈ L I, w z * 2 ^ ((L I).filter (G.Adj z)).card ≤ 1)
    (hopt : ∀ I ∈ ind G k, ∀ z ∈ L I, sel G I z ∈ opt z)
    (hdec : ∀ z a, a ∈ nbo G z → w z * ((opt z).filter (fun T => a ∈ T)).card ≤ 1)
    (hφ : ∀ I, 0 ≤ φ I) (hβ : ∀ J x, 0 ≤ β J x)
    (hb : ∀ I ∈ ind G k, ∀ C ∈ freeCircuits (sel G I) G.Adj (L I), ∀ x ∈ cover (sel G I) C,
      φ I / C.card ≤ β (exch G I C) x) :
    ∑ I ∈ ind G k, φ I * (∑ z ∈ L I, w z - (cover (sel G I) (L I)).card) ≤
      ∑ J ∈ ind G k, ∑ x, β J x := by
  set K : Finset (Σ _ : Finset V, Finset V) :=
    (ind G k).sigma (fun I => freeCircuits (sel G I) G.Adj (L I)) with hK
  have fact : ∀ q ∈ K, q.1 ∈ ind G k ∧ IsCircuit (sel G q.1) q.2 ∧ Free G.Adj q.2 ∧
      (∀ z ∈ q.2, z ∉ q.1) ∧ (∀ z ∈ q.2, 2 ≤ (sel G q.1 z).card) ∧ q.2 ⊆ L q.1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    obtain ⟨h3, h4, h5⟩ := mem_freeCircuits.1 h2
    exact ⟨h1, h4, h5, fun z hz => (hL _ h1 z (h3 hz)).1, fun z hz => (hL _ h1 z (h3 hz)).2, h3⟩
  calc ∑ I ∈ ind G k, φ I * (∑ z ∈ L I, w z - (cover (sel G I) (L I)).card)
      ≤ ∑ I ∈ ind G k, φ I * ∑ C ∈ freeCircuits (sel G I) G.Adj (L I), ∏ z ∈ C, w z :=
        sum_le_sum fun I hI => mul_le_mul_of_nonneg_left
          (weighted_circuits (fun _ _ h => h.symm) (fun z => G.irrefl) (L I) w
            (fun z _ => hw0 z) (hw1 I hI)) (hφ I)
    _ = ∑ q ∈ K, φ q.1 * ∏ z ∈ q.2, w z := by
        rw [hK, sum_sigma]
        exact sum_congr rfl fun I _ => mul_sum _ _ _
    _ ≤ ∑ q ∈ K, ∑ x, if x ∈ cover (sel G q.1) q.2 then
          β (exch G q.1 q.2) x * ∏ z ∈ q.2, w z else 0 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fact q hq
        have hpos : (0 : ℝ) < q.2.card := Nat.cast_pos.2 (card_pos.2 h2.1)
        have hw : 0 ≤ ∏ z ∈ q.2, w z := prod_nonneg fun z _ => hw0 z
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        calc φ q.1 * ∏ z ∈ q.2, w z
            = ∑ x ∈ cover (sel G q.1) q.2, φ q.1 / q.2.card * ∏ z ∈ q.2, w z := by
              rw [sum_const, h2.card_cover h5, nsmul_eq_mul]
              field_simp
          _ ≤ _ := sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
              (hb q.1 h1 q.2 (mem_sigma.1 hq).2 x hx) hw
    _ = ∑ x, ∑ J ∈ ind G k, ∑ q ∈ K with exch G q.1 q.2 = J,
          if x ∈ cover (sel G q.1) q.2 then
            β (exch G q.1 q.2) x * ∏ z ∈ q.2, w z else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => (sum_fiberwise_of_maps_to (fun q hq => ?_) _).symm
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fact q hq
        exact exch_mem h1 h2 h3 h4 h5
    _ ≤ ∑ x, ∑ J ∈ ind G k, β J x := by
        refine sum_le_sum fun x _ => sum_le_sum fun J _ => ?_
        have e : (∑ q ∈ K with exch G q.1 q.2 = J, if x ∈ cover (sel G q.1) q.2 then
            β (exch G q.1 q.2) x * ∏ z ∈ q.2, w z else 0) =
            β J x * ∑ q ∈ K with (exch G q.1 q.2 = J ∧ x ∈ cover (sel G q.1) q.2),
              ∏ z ∈ q.2, w z := by
          rw [← filter_filter, sum_filter (p := fun q : (Σ _ : Finset V, Finset V) =>
            x ∈ cover (sel G q.1) q.2), mul_sum]
          refine sum_congr rfl fun q hq => ?_
          rw [(mem_filter.1 hq).2]
          split_ifs <;> simp
        rw [e]
        refine mul_le_of_le_one_right (hβ J x) ?_
        set Q := K.filter (fun q => exch G q.1 q.2 = J ∧ x ∈ cover (sel G q.1) q.2) with hQ
        have inj : Set.InjOn (fun q : (Σ _ : Finset V, Finset V) =>
            (cover (sel G q.1) q.2, q.2)) Q := by
          intro q hq q' hq' heq
          obtain ⟨hq, hj, _⟩ := mem_filter.1 (mem_coe.1 hq)
          obtain ⟨hq', hj', _⟩ := mem_filter.1 (mem_coe.1 hq')
          have u := exch_undo (G := G) (fact q hq).2.2.2.1
          have u' := exch_undo (G := G) (fact q' hq').2.2.2.1
          simp only [Prod.mk.injEq] at heq
          have h1 : q.1 = q'.1 := by rw [← u, ← u', hj, hj', heq.1, heq.2]
          exact Sigma.ext h1 (heq_of_eq heq.2)
        have := decode (nbo G) J opt w hw0 hdec
          (Q.image (fun q => (cover (sel G q.1) q.2, q.2))) x (by
            intro p hp
            obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
            obtain ⟨hq, hj, hx⟩ := mem_filter.1 hq
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fact q hq
            refine ⟨?_, hx⟩
            rw [← hj]
            exact exch_config h1 h2 h3 h5 opt (fun z hz => hopt _ h1 z (h6 hz)))
        rwa [sum_image inj] at this
    _ = ∑ J ∈ ind G k, ∑ x, β J x := sum_comm

/-! ### Exchanges of two vertices -/

/-- Remove `x, e` and insert `y, v`. -/
def switch (I : Finset V) (x e y v : V) : Finset V := (I \ {x, e}) ∪ {y, v}

section two

variable {k : ℕ} {I : Finset V} {x e y v : V} (hI : I ∈ ind G k) (hxe : x ≠ e)
  (hy : sel G I y = {x, e}) (hv : sel G I v = {x}) (hyI : y ∉ I) (hvI : v ∉ I)
  (hyv : ¬ G.Adj y v)
include hI hxe hy hv hyI hvI

omit hyI hvI in
theorem switch_ne : y ≠ v := by
  rintro rfl
  rw [hy] at hv
  have : e ∈ ({x} : Finset V) := hv ▸ mem_insert_of_mem (mem_singleton_self e)
  exact hxe (mem_singleton.1 this).symm

include hyv in
theorem switch_mem : switch I x e y v ∈ ind G k := by
  obtain ⟨hi, hk⟩ := mem_ind.1 hI
  have hx : x ∈ sel G I y := by simp [hy]
  have he : e ∈ sel G I y := by simp [hy]
  have hsub : ({x, e} : Finset V) ⊆ I := by
    intro a ha
    rw [← hy] at ha
    exact (mem_sel.1 ha).1
  have a1 : ∀ a ∈ I \ {x, e}, ¬ G.Adj y a := fun a ha h =>
    (mem_sdiff.1 ha).2 (hy ▸ mem_sel.2 ⟨(mem_sdiff.1 ha).1, h⟩)
  have a2 : ∀ a ∈ I \ {x, e}, ¬ G.Adj v a := fun a ha h => by
    have : a ∈ ({x} : Finset V) := hv ▸ mem_sel.2 ⟨(mem_sdiff.1 ha).1, h⟩
    exact (mem_sdiff.1 ha).2 (by rw [mem_singleton.1 this]; simp)
  have hne := switch_ne hI hxe hy hv
  refine mem_ind.2 ⟨?_, ?_⟩
  · intro a ha b hb
    simp only [switch, mem_union, mem_insert, mem_singleton] at ha hb
    rcases ha with ha | rfl | rfl <;> rcases hb with hb | rfl | rfl
    · exact hi a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1
    · exact fun h => a1 a ha h.symm
    · exact fun h => a2 a ha h.symm
    · exact a1 b hb
    · exact G.irrefl
    · exact hyv
    · exact a2 b hb
    · exact fun h => hyv h.symm
    · exact G.irrefl
  · have hdis : Disjoint (I \ {x, e}) ({y, v} : Finset V) := by
      rw [disjoint_left]
      intro a ha hb
      rcases mem_insert.1 hb with rfl | hb
      · exact hyI (mem_sdiff.1 ha).1
      · exact hvI (mem_singleton.1 hb ▸ (mem_sdiff.1 ha).1)
    rw [switch, card_union_of_disjoint hdis, card_sdiff_of_subset hsub, card_pair hxe,
      card_pair hne]
    have := card_le_card hsub
    rw [card_pair hxe] at this
    omega

omit hyI hvI hxe in
theorem sel_switch : sel G (switch I x e y v) x = {y, v} := by
  have hx : x ∈ sel G I y := by simp [hy]
  have hx' : x ∈ sel G I v := by simp [hv]
  ext a
  simp only [mem_sel, switch, mem_union, mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h, ha⟩
    · exact absurd ha ((mem_ind.1 hI).1 x (mem_sel.1 hx).1 a h.1)
    · exact h
  · rintro (rfl | rfl)
    · exact ⟨by simp, (mem_sel.1 hx).2.symm⟩
    · exact ⟨by simp, (mem_sel.1 hx').2.symm⟩

omit hxe hv hI in
theorem switch_undo : (switch I x e y v \ {y, v}) ∪ {x, e} = I := by
  have hx : x ∈ I := (mem_sel.1 (by simp [hy] : x ∈ sel G I y)).1
  have he : e ∈ I := (mem_sel.1 (by simp [hy] : e ∈ sel G I y)).1
  ext a
  simp only [switch, mem_union, mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro (⟨h | h, h'⟩ | rfl | rfl)
    · exact h.1
    · exact absurd h h'
    · exact hx
    · exact he
  · intro ha
    by_cases h : a = x ∨ a = e
    · exact Or.inr h
    · refine Or.inl ⟨Or.inl ⟨ha, h⟩, ?_⟩
      rintro (rfl | rfl)
      · exact hyI ha
      · exact hvI ha

end two

/-- Payments along exchanges of two vertices. At `x ∈ X I` the label `y I x` has exactly the hits
`x` and `e I x`. For every `v ∈ T I x`, whose only hit is `x`, an amount `p I x` goes to the vertex
`x` of the output. -/
theorem switch_transfer (k : ℕ) (X : Finset V → Finset V) (y e : Finset V → V → V)
    (T : Finset V → V → Finset V) (p : Finset V → V → ℝ) (γ : Finset V → V → V → ℝ)
    (hy : ∀ I ∈ ind G k, ∀ x ∈ X I, x ≠ e I x ∧ sel G I (y I x) = {x, e I x} ∧ y I x ∉ I)
    (hT : ∀ I ∈ ind G k, ∀ x ∈ X I, ∀ v ∈ T I x,
      sel G I v = {x} ∧ v ∉ I ∧ ¬ G.Adj (y I x) v)
    (hγ : ∀ J x u, 0 ≤ γ J x u)
    (hp : ∀ I ∈ ind G k, ∀ x ∈ X I, ∀ v ∈ T I x,
      (((nbo G (y I x)).card : ℝ) - 1) * p I x ≤ γ (switch I x (e I x) (y I x) v) x (y I x)) :
    ∑ I ∈ ind G k, ∑ x ∈ X I, (T I x).card * p I x ≤
      ∑ J ∈ ind G k, ∑ x, ∑ u ∈ sel G J x, γ J x u := by
  set K : Finset (Σ _ : Finset V, Σ _ : V, V) :=
    (ind G k).sigma (fun I => (X I).sigma (fun x => T I x)) with hK
  have fact : ∀ q ∈ K, q.1 ∈ ind G k ∧ q.2.1 ∈ X q.1 ∧ q.2.2 ∈ T q.1 q.2.1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    exact ⟨h1, mem_sigma.1 h2⟩
  let key : (Σ _ : Finset V, Σ _ : V, V) → (Σ _ : Finset V, Σ _ : V, V) := fun q =>
    ⟨switch q.1 q.2.1 (e q.1 q.2.1) (y q.1 q.2.1) q.2.2, q.2.1, y q.1 q.2.1⟩
  set R : Finset (Σ _ : Finset V, Σ _ : V, V) :=
    (ind G k).sigma (fun J => univ.sigma (fun x => sel G J x)) with hR
  have maps : ∀ q ∈ K, key q ∈ R := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := fact q hq
    obtain ⟨a1, a2, a3⟩ := hy _ h1 _ h2
    obtain ⟨b1, b2, b3⟩ := hT _ h1 _ h2 _ h3
    refine mem_sigma.2 ⟨switch_mem h1 a1 a2 b1 a3 b2 b3, mem_sigma.2 ⟨mem_univ _, ?_⟩⟩
    change y q.1 q.2.1 ∈ sel G (switch q.1 q.2.1 (e q.1 q.2.1) (y q.1 q.2.1) q.2.2) q.2.1
    rw [sel_switch h1 a2 b1]
    simp
  calc ∑ I ∈ ind G k, ∑ x ∈ X I, (T I x).card * p I x
      = ∑ q ∈ K, p q.1 q.2.1 := by
        rw [hK, sum_sigma]
        refine sum_congr rfl fun I _ => ?_
        rw [sum_sigma]
        exact sum_congr rfl fun x _ => by simp
    _ = ∑ r ∈ R, ∑ q ∈ K with key q = r, p q.1 q.2.1 := (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ r ∈ R, γ r.1 r.2.1 r.2.2 := by
        refine sum_le_sum fun r _ => ?_
        set Q := K.filter (fun q => key q = r) with hQ
        by_cases hne : Q.Nonempty
        · -- the removed vertex `e` determines the input
          have hr : ∀ q ∈ Q, q ∈ K ∧ switch q.1 q.2.1 (e q.1 q.2.1) (y q.1 q.2.1) q.2.2 = r.1 ∧
              q.2.1 = r.2.1 ∧ y q.1 q.2.1 = r.2.2 := by
            intro q hq
            obtain ⟨hq', rfl⟩ := mem_filter.1 hq
            exact ⟨hq', rfl, rfl, rfl⟩
          have hcard : Q.card ≤ ((nbo G r.2.2).erase r.2.1).card := by
            apply card_le_card_of_injOn (fun q => e q.1 q.2.1)
            · intro q hq
              obtain ⟨hqK, _, h2, h3⟩ := hr q hq
              obtain ⟨g1, g2, g3⟩ := fact q hqK
              obtain ⟨a1, a2, a3⟩ := hy _ g1 _ g2
              rw [mem_coe, mem_erase, ← h2, ← h3]
              have : e q.1 q.2.1 ∈ sel G q.1 (y q.1 q.2.1) := by rw [a2]; simp
              exact ⟨a1.symm, mem_nbo.2 (mem_sel.1 this).2⟩
            · intro q hq q' hq' heq
              obtain ⟨hqK, t1, t2, t3⟩ := hr q hq
              obtain ⟨hqK', t1', t2', t3'⟩ := hr q' hq'
              obtain ⟨g1, g2, g3⟩ := fact q hqK
              obtain ⟨g1', g2', g3'⟩ := fact q' hqK'
              obtain ⟨a1, a2, a3⟩ := hy _ g1 _ g2
              obtain ⟨a1', a2', a3'⟩ := hy _ g1' _ g2'
              obtain ⟨b1, b2, b3⟩ := hT _ g1 _ g2 _ g3
              obtain ⟨b1', b2', b3'⟩ := hT _ g1' _ g2' _ g3'
              have s := sel_switch g1 a2 b1
              have s' := sel_switch g1' a2' b1'
              have n := switch_ne g1 a1 a2 b1
              have n' := switch_ne g1' a1' a2' b1'
              have ev : q.2.2 = q'.2.2 := by
                have e1 : ({y q.1 q.2.1, q.2.2} : Finset V) = {y q'.1 q'.2.1, q'.2.2} := by
                  rw [← s, ← s', t1, t1', t2, t2']
                rw [t3, t3'] at e1
                rw [t3] at n
                have : q.2.2 ∈ ({r.2.2, q'.2.2} : Finset V) := e1 ▸ (by simp)
                rcases mem_insert.1 this with h | h
                · exact absurd h.symm n
                · exact mem_singleton.1 h
              have u := switch_undo a2 a3 b2
              have u' := switch_undo a2' a3' b2'
              have e1 : q.1 = q'.1 := by
                simp only at heq
                rw [← u, ← u', t1, t1', t3, t3', ev, heq, t2, t2']
              have e2 : q.2.1 = q'.2.1 := t2.trans t2'.symm
              obtain ⟨I, x, v⟩ := q
              obtain ⟨I', x', v'⟩ := q'
              simp only at e1 e2 ev
              subst e1; subst e2; subst ev; rfl
          have hpos : (0 : ℝ) < Q.card := Nat.cast_pos.2 hne.card_pos
          have hle : ∀ q ∈ Q, (Q.card : ℝ) * p q.1 q.2.1 ≤ γ r.1 r.2.1 r.2.2 := by
            intro q hq
            obtain ⟨hqK, t1, t2, t3⟩ := hr q hq
            obtain ⟨g1, g2, g3⟩ := fact q hqK
            have h := hp _ g1 _ g2 _ g3
            rw [t1, t3, t2] at h
            by_cases hneg : 0 ≤ p q.1 r.2.1
            · refine le_trans ?_ h
              rw [t2]
              refine mul_le_mul_of_nonneg_right ?_ hneg
              have hm : r.2.1 ∈ nbo G r.2.2 := by
                obtain ⟨a1, a2, a3⟩ := hy _ g1 _ g2
                have : q.2.1 ∈ sel G q.1 (y q.1 q.2.1) := by rw [a2]; simp
                rw [← t2, ← t3]
                exact mem_nbo.2 (mem_sel.1 this).2
              have := card_erase_add_one hm
              have h' : (Q.card : ℝ) ≤ ((nbo G r.2.2).erase r.2.1).card := Nat.cast_le.2 hcard
              have h'' : (((nbo G r.2.2).erase r.2.1).card : ℝ) + 1 = (nbo G r.2.2).card := by
                exact_mod_cast this
              linarith
            · push Not at hneg
              rw [t2]
              exact (mul_nonpos_of_nonneg_of_nonpos hpos.le hneg.le).trans (hγ _ _ _)
          have := sum_le_sum hle
          rw [← mul_sum, sum_const, nsmul_eq_mul] at this
          exact le_of_mul_le_mul_left this hpos
        · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]
          exact hγ _ _ _
    _ = ∑ J ∈ ind G k, ∑ x, ∑ u ∈ sel G J x, γ J x u := by
        rw [hR, sum_sigma]
        exact sum_congr rfl fun J _ => sum_sigma _ _ _

end FixedSize
