import FixedSize.Exchange
import FixedSize.Scalars
import FixedSize.FreeVolume

/-!
# The overlap inequality for closed degrees at most nine

Marks are vertices of closed degree three to five with exactly two selected neighbours, both of
large degree. Payments along circuits of marks, along exchanges of two vertices and inside a fixed
set compensate for the negative contributions of the marks.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Closed degree. -/
def cd (v : V) : ℕ := (nb G v).card

variable {G}

theorem cd_eq (v : V) : cd G v = (nbo G v).card + 1 := card_nb v

theorem sel_empty_of_mem {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {v : V} (hv : v ∈ I) :
    sel G I v = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  exact (mem_ind.1 hI).1 v hv a (mem_sel.1 ha).1 (mem_sel.1 ha).2

theorem notMem_of_sel {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {v : V}
    (h : (sel G I v).Nonempty) : v ∉ I := fun hv => by
  rw [sel_empty_of_mem hI hv] at h; exact not_nonempty_empty h

variable (G)

/-- The number of available vertices divided by the size. -/
def ratio (k : ℕ) (I : Finset V) : ℝ := ((FreeVolume.avail G I).card : ℝ) / k

def prim (I : Finset V) : Finset V := univ.filter fun z =>
  z ∉ I ∧ (sel G I z).card = 2 ∧ (cd G z = 3 ∨ cd G z = 4) ∧ ∀ a ∈ sel G I z, 5 ≤ cd G a

/-- The selected neighbours of the primary marks. -/
def ends (I : Finset V) : Finset V := cover (sel G I) (prim G I)

def aux (I : Finset V) : Finset V := univ.filter fun z =>
  z ∉ I ∧ (sel G I z).card = 2 ∧ cd G z = 5 ∧ ∀ a ∈ sel G I z, 8 ≤ cd G a ∧ a ∈ ends G I

def marks (I : Finset V) : Finset V := prim G I ∪ aux G I

variable {G}

theorem mem_prim {I : Finset V} {z : V} : z ∈ prim G I ↔ z ∉ I ∧ (sel G I z).card = 2 ∧
    (cd G z = 3 ∨ cd G z = 4) ∧ ∀ a ∈ sel G I z, 5 ≤ cd G a := by simp [prim]

theorem mem_aux {I : Finset V} {z : V} : z ∈ aux G I ↔ z ∉ I ∧ (sel G I z).card = 2 ∧
    cd G z = 5 ∧ ∀ a ∈ sel G I z, 8 ≤ cd G a ∧ a ∈ ends G I := by simp [aux]

theorem mem_ends {I : Finset V} {x : V} : x ∈ ends G I ↔ ∃ z ∈ prim G I, x ∈ sel G I z := mem_cover

theorem mark_facts {I : Finset V} {z : V} (hz : z ∈ marks G I) : z ∉ I ∧ (sel G I z).card = 2 ∧
    3 ≤ cd G z ∧ cd G z ≤ 5 ∧ ∀ a ∈ sel G I z, 5 ≤ cd G a ∧ a ∈ ends G I ∧
      (cd G z = 5 → 8 ≤ cd G a) := by
  rcases mem_union.1 hz with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := mem_prim.1 h
    exact ⟨h1, h2, by omega, by omega, fun a ha =>
      ⟨h4 a ha, mem_ends.2 ⟨z, h, ha⟩, fun e => by omega⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := mem_aux.1 h
    exact ⟨h1, h2, by omega, by omega, fun a ha =>
      ⟨by have := (h4 a ha).1; omega, (h4 a ha).2, fun _ => (h4 a ha).1⟩⟩

theorem cover_marks (I : Finset V) : cover (sel G I) (marks G I) = ends G I := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z, hz, h⟩ := mem_cover.1 hx
    exact ((mark_facts hz).2.2.2.2 x h).2.1
  · exact cover_mono subset_union_left

theorem ends_facts {I : Finset V} {x : V} (hx : x ∈ ends G I) : x ∈ I ∧ 5 ≤ cd G x := by
  obtain ⟨z, hz, h⟩ := mem_ends.1 hx
  exact ⟨(mem_sel.1 h).1, (mem_prim.1 hz).2.2.2 x h⟩

theorem exists_label {I : Finset V} {x : V} (hx : x ∈ ends G I) :
    ∃ z e, z ∈ prim G I ∧ x ≠ e ∧ sel G I z = {x, e} ∧
      (cd G z = 4 → ∀ y ∈ prim G I, x ∈ sel G I y → cd G y = 4) := by
  have aux (z : V) (hz : z ∈ prim G I) (h : x ∈ sel G I z) : ∃ e, x ≠ e ∧ sel G I z = {x, e} := by
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (mem_prim.1 hz).2.1
    rw [he] at h
    rcases mem_insert.1 h with rfl | h
    · exact ⟨b, hab, he⟩
    · rw [mem_singleton] at h
      subst h
      exact ⟨a, hab.symm, by rw [he, pair_comm]⟩
  by_cases h3 : ∃ z ∈ prim G I, x ∈ sel G I z ∧ cd G z = 3
  · obtain ⟨z, hz, h, hc⟩ := h3
    obtain ⟨e, he, hs⟩ := aux z hz h
    exact ⟨z, e, hz, he, hs, fun h => by omega⟩
  · push Not at h3
    obtain ⟨z, hz, h⟩ := mem_ends.1 hx
    obtain ⟨e, he, hs⟩ := aux z hz h
    refine ⟨z, e, hz, he, hs, fun _ y hy hxy => ?_⟩
    have := h3 y hy hxy
    have := (mem_prim.1 hy).2.2.1
    omega

variable (G)

/-- The chosen primary mark at `x`. -/
def lab (I : Finset V) (x : V) : V := if h : x ∈ ends G I then (exists_label h).choose else x

/-- The other selected neighbour of the chosen mark. -/
def oth (I : Finset V) (x : V) : V :=
  if h : x ∈ ends G I then (exists_label h).choose_spec.choose else x

variable {G}

theorem lab_spec {I : Finset V} {x : V} (hx : x ∈ ends G I) :
    lab G I x ∈ prim G I ∧ x ≠ oth G I x ∧ sel G I (lab G I x) = {x, oth G I x} ∧
      (cd G (lab G I x) = 4 → ∀ y ∈ prim G I, x ∈ sel G I y → cd G y = 4) := by
  have := (exists_label hx).choose_spec.choose_spec
  simpa only [lab, oth, hx, dite_true] using this

variable (G)

/-- Vertices whose only selected neighbour is `x` and which receive a switched payment. -/
def singles (I : Finset V) (x : V) : Finset V := univ.filter fun v =>
  sel G I v = {x} ∧ v ∉ I ∧ ¬ G.Adj (lab G I x) v

/-- Vertices with several selected neighbours which receive a direct payment from `x`. -/
def multis (I : Finset V) (x : V) : Finset V := univ.filter fun v =>
  x ∈ sel G I v ∧ 2 ≤ (sel G I v).card ∧ v ∉ marks G I ∧ ¬ G.Adj (lab G I x) v

/-- The amount of one incidence payment. -/
def amount (k : ℕ) (I : Finset V) (x : V) : ℝ :=
  price (ratio G k I) / den (cd G (lab G I x)) (cd G x)

/-- The weight of a label. -/
def weight (z : V) : ℝ := if 3 ≤ cd G z ∧ cd G z ≤ 5 then markWeight (cd G z) else 0

variable {G}

theorem markWeight_pos (s : ℕ) : (0 : ℝ) < markWeight s := by
  unfold markWeight; split_ifs <;> norm_num

theorem weight_nonneg (z : V) : 0 ≤ weight G z := by
  unfold weight; split_ifs
  · exact (markWeight_pos _).le
  · exact le_rfl

theorem weight_mark {I : Finset V} {z : V} (hz : z ∈ marks G I) :
    weight G z = markWeight (cd G z) := by
  have := mark_facts hz
  exact ite_eq_left ⟨this.2.2.1, this.2.2.2.1⟩

/-- The number of neighbours of `x` that receive nothing is small. -/
theorem count_targets {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {x : V} (hx : x ∈ ends G I) :
    cd G x + 2 ≤ (singles G I x).card + (multis G I x).card +
      ((marks G I).filter (fun z => x ∈ sel G I z)).card + cd G (lab G I x) := by
  obtain ⟨hl, hne, hs, _⟩ := lab_spec hx
  have hxI := (ends_facts hx).1
  have hoI : oth G I x ∈ I := (mem_sel.1 (by rw [hs]; simp : oth G I x ∈ sel G I (lab G I x))).1
  have cov : nbo G x ⊆ ((singles G I x ∪ multis G I x) ∪
      (marks G I).filter (fun z => x ∈ sel G I z)) ∪ (nbo G (lab G I x) \ {x, oth G I x}) := by
    intro v hv
    have hxv : x ∈ sel G I v := mem_sel.2 ⟨hxI, (mem_nbo.1 hv).symm⟩
    have hvI : v ∉ I := notMem_of_sel hI ⟨x, hxv⟩
    simp only [mem_union, mem_filter, mem_sdiff, singles, multis, mem_univ, true_and]
    by_cases ha : G.Adj (lab G I x) v
    · right
      refine ⟨mem_nbo.2 ha, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hvI (h ▸ hxI), fun h => hvI (h ▸ hoI)⟩
    · left
      by_cases hm : v ∈ marks G I
      · exact Or.inr ⟨hm, hxv⟩
      · left
        by_cases h2 : 2 ≤ (sel G I v).card
        · exact Or.inr ⟨hxv, h2, hm, ha⟩
        · left
          refine ⟨?_, hvI, ha⟩
          exact (eq_of_subset_of_card_le (singleton_subset_iff.2 hxv)
            (by rw [card_singleton]; omega)).symm
  have h1 := card_le_card cov
  have h2 := card_union_le ((singles G I x ∪ multis G I x) ∪
      (marks G I).filter (fun z => x ∈ sel G I z)) (nbo G (lab G I x) \ {x, oth G I x})
  have h3 := card_union_le (singles G I x ∪ multis G I x)
      ((marks G I).filter (fun z => x ∈ sel G I z))
  have h4 := card_union_le (singles G I x) (multis G I x)
  have hsub : ({x, oth G I x} : Finset V) ⊆ nbo G (lab G I x) := by
    rw [← hs]; exact inter_subset_right
  have h5 := card_sdiff_of_subset hsub
  have h6 := card_le_card hsub
  rw [card_pair hne] at h5 h6
  have h7 := cd_eq (G := G) x
  have h8 := cd_eq (G := G) (lab G I x)
  omega

theorem den_pos {s x : ℕ} (hx : 5 ≤ x) : (0 : ℝ) < den s x ∧ (x : ℝ) - 2 ≤ den s x := by
  have : (5 : ℝ) ≤ x := by exact_mod_cast hx
  unfold den; split_ifs <;> constructor <;> linarith

theorem amount_nonneg {k : ℕ} {I : Finset V} {x : V} (hx : x ∈ ends G I) : 0 ≤ amount G k I x :=
  div_nonneg (price_nonneg _) (den_pos (ends_facts hx).2).1.le

/-- What the set `I` pays is at least what its marks need. -/
theorem payments {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) :
    ∑ z ∈ marks G I, price (ratio G k I) *
        (markWeight (cd G z) - ∑ x ∈ sel G I z, 1 / den (cd G z) (cd G x)) ≤
      price (ratio G k I) * (∑ z ∈ marks G I, weight G z - (cover (sel G I) (marks G I)).card) +
      ∑ x ∈ ends G I, (singles G I x).card * amount G k I x +
      ∑ x ∈ ends G I, (multis G I x).card * amount G k I x := by
  set b := price (ratio G k I) with hb
  have hb0 : 0 ≤ b := price_nonneg _
  have swap : ∑ z ∈ marks G I, ∑ x ∈ sel G I z, (1 : ℝ) / den (cd G z) (cd G x) =
      ∑ x ∈ ends G I, ∑ z ∈ marks G I with x ∈ sel G I z, 1 / den (cd G z) (cd G x) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨((mark_facts hz).2.2.2.2 x h).2.1, h⟩, fun h => h.2⟩
  have each : ∀ x ∈ ends G I, b - b * ∑ z ∈ marks G I with x ∈ sel G I z,
      1 / den (cd G z) (cd G x) ≤
      (singles G I x).card * amount G k I x + (multis G I x).card * amount G k I x := by
    intro x hx
    obtain ⟨hl, hne, hs, h4⟩ := lab_spec hx
    have hx5 := (ends_facts hx).2
    have hd := (den_pos (s := cd G (lab G I x)) hx5).1
    have hcount := count_targets hI hx
    have hl34 := (mem_prim.1 hl).2.2.1
    set t := ((marks G I).filter (fun z => x ∈ sel G I z)).card with ht
    have h1 : (t : ℝ) * (1 / den (cd G (lab G I x)) (cd G x)) ≤
        ∑ z ∈ marks G I with x ∈ sel G I z, 1 / den (cd G z) (cd G x) := by
      rw [ht, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hz, hxz⟩ := mem_filter.1 hz
      apply one_div_le_one_div_of_le (den_pos hx5).1
      have hz3 : cd G z = 3 → cd G (lab G I x) = 3 := by
        intro e
        by_contra h
        have h' : cd G (lab G I x) = 4 := by omega
        rcases mem_union.1 hz with hz | hz
        · have := h4 h' z hz hxz; omega
        · have := (mem_aux.1 hz).2.2.1; omega
      unfold den
      split_ifs <;> first | linarith | (exfalso; tauto)
    have h2 : den (cd G (lab G I x)) (cd G x) ≤
        ((singles G I x).card : ℝ) + (multis G I x).card + t := by
      have : (cd G x : ℝ) + 2 ≤ (singles G I x).card + (multis G I x).card + t +
          cd G (lab G I x) := by exact_mod_cast hcount
      unfold den
      rcases hl34 with h | h <;> rw [h] at this ⊢ <;> norm_num at this ⊢ <;> linarith
    unfold amount
    rw [← hb]
    calc b - b * ∑ z ∈ marks G I with x ∈ sel G I z, 1 / den (cd G z) (cd G x)
        ≤ b - b * (t * (1 / den (cd G (lab G I x)) (cd G x))) := by
          have := mul_le_mul_of_nonneg_left h1 hb0
          linarith
      _ = (den (cd G (lab G I x)) (cd G x) - t) * (b / den (cd G (lab G I x)) (cd G x)) := by
          field_simp
      _ ≤ ((singles G I x).card + (multis G I x).card) *
            (b / den (cd G (lab G I x)) (cd G x)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hb0 hd.le)
      _ = _ := by ring
  have tot := sum_le_sum each
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← swap, sum_add_distrib] at tot
  rw [← mul_sum, sum_sub_distrib, cover_marks,
    sum_congr rfl (fun z hz => weight_mark (G := G) hz)]
  linarith

/-! ### How the ratio changes -/

theorem avail_exchange (I J : Finset V) :
    FreeVolume.avail G J ⊆ FreeVolume.avail G I ∪ (I \ J).biUnion (nb G) := by
  intro v hv
  simp only [FreeVolume.avail, mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at hv ⊢
  by_cases h : Disjoint I (nb G v)
  · exact Or.inl h
  · right
    obtain ⟨a, ha, hav⟩ := not_disjoint_iff.1 h
    refine ⟨a, mem_sdiff.2 ⟨ha, fun h' => disjoint_left.1 hv h' hav⟩, ?_⟩
    rwa [mem_nb_comm]

theorem ratio_exchange (hD : ∀ v, cd G v ≤ 9) {k : ℕ} (hk : 0 < k) {I J : Finset V} {n : ℕ}
    (hn : (I \ J).card ≤ n) (hnk : 90 * n ≤ k) : ratio G k J - 1 / 10 ≤ ratio G k I := by
  have h1 := card_le_card (avail_exchange (G := G) I J)
  have h2 := card_union_le (FreeVolume.avail G I) ((I \ J).biUnion (nb G))
  have h3 : ((I \ J).biUnion (nb G)).card ≤ (I \ J).card * 9 :=
    card_biUnion_le_card_mul _ _ _ fun v _ => hD v
  have h4 : (FreeVolume.avail G J).card * 10 ≤ (FreeVolume.avail G I).card * 10 + k := by omega
  have h5 : ((FreeVolume.avail G J).card : ℝ) * 10 ≤ (FreeVolume.avail G I).card * 10 + k := by
    exact_mod_cast h4
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold ratio
  rw [sub_le_iff_le_add, div_le_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne']
  linarith

/-! ### Received payments -/

variable (G)

/-- A bound for the circuit payments received by `(J, x)`. -/
def circuitIn (k : ℕ) (J : Finset V) (x : V) : ℝ :=
  if 5 ≤ cd G x ∧ (sel G J x).card = 2 ∧
      ∀ u ∈ sel G J x, 3 ≤ cd G u ∧ cd G u ≤ 5 ∧ (cd G u = 5 → 8 ≤ cd G x)
  then max (price (ratio G k J - 1 / 10) / 2) (27 / 1200) else 0

/-- A bound for the switched payments received by `(J, x)` through `u`. -/
def switchIn (k : ℕ) (J : Finset V) (x u : V) : ℝ :=
  if (sel G J x).card = 2 then switched (price (ratio G k J - 1 / 10)) (cd G x) (cd G u) else 0

/-- The direct payments received by `(J, v)`. -/
def directIn (k : ℕ) (J : Finset V) (v : V) : ℝ :=
  ∑ x ∈ (ends G J).filter (fun x => v ∈ multis G J x), amount G k J x

variable {G}

theorem switched_nonneg {t : ℝ} (ht : 0 ≤ t) (s x : ℕ) : 0 ≤ switched t s x := by
  unfold switched
  split_ifs with h
  · have : (5 : ℝ) ≤ s := by exact_mod_cast h
    exact div_nonneg ht (by linarith)
  · have : (5 : ℝ) ≤ s := by exact_mod_cast h
    exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl
  · exact le_rfl

theorem direct_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℕ) : 0 ≤ direct t x := by
  unfold direct
  split_ifs with h
  · have : (5 : ℝ) ≤ x := by exact_mod_cast h
    exact div_nonneg ht (by linarith)
  · exact le_rfl

theorem circuit_payments (hD : ∀ v, cd G v ≤ 9) {k : ℕ} (hk : 600 ≤ k) :
    ∑ I ∈ ind G k, price (ratio G k I) *
        (∑ z ∈ marks G I, weight G z - (cover (sel G I) (marks G I)).card) ≤
      ∑ J ∈ ind G k, ∑ x, circuitIn G k J x := by
  refine circuit_transfer k (marks G) (weight G) (fun z => powersetCard 2 (nbo G z))
    (fun I => price (ratio G k I)) (circuitIn G k) ?_ weight_nonneg ?_ ?_ ?_
    (fun _ => price_nonneg _) ?_ ?_
  · intro I _ z hz
    have := mark_facts hz
    exact ⟨this.1, this.2.1.ge⟩
  · -- conflicts
    intro I _ z hz
    obtain ⟨h1, h2, h3, h4, _⟩ := mark_facts hz
    have hsub : (marks G I).filter (G.Adj z) ⊆ nbo G z \ sel G I z := by
      intro y hy
      obtain ⟨hy, hzy⟩ := mem_filter.1 hy
      exact mem_sdiff.2 ⟨mem_nbo.2 hzy, fun h => (mark_facts hy).1 (mem_sel.1 h).1⟩
    have hs : sel G I z ⊆ nbo G z := inter_subset_right
    have h5 := card_le_card hsub
    rw [card_sdiff_of_subset hs, h2] at h5
    have h6 := cd_eq (G := G) z
    have h7 : ((marks G I).filter (G.Adj z)).card ≤ cd G z - 3 := by omega
    rw [weight_mark hz]
    calc (markWeight (cd G z) : ℝ) * 2 ^ ((marks G I).filter (G.Adj z)).card
        ≤ markWeight (cd G z) * 2 ^ (cd G z - 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h7) (markWeight_pos _).le
      _ ≤ 1 := by
          generalize cd G z = s at h3 h4
          interval_cases s <;> norm_num [markWeight]
  · intro I _ z hz
    exact mem_powersetCard.2 ⟨inter_subset_right, (mark_facts hz).2.1⟩
  · -- possible decodings
    intro z a ha
    have hc : ((powersetCard 2 (nbo G z)).filter (fun T => a ∈ T)).card ≤
        (powersetCard 1 ((nbo G z).erase a)).card := by
      apply card_le_card_of_injOn (fun T => T.erase a)
      · intro T hT
        obtain ⟨hT, haT⟩ := mem_filter.1 (mem_coe.1 hT)
        obtain ⟨hT, hc⟩ := mem_powersetCard.1 hT
        exact mem_coe.2 (mem_powersetCard.2 ⟨erase_subset_erase _ hT, by
          rw [card_erase_of_mem haT, hc]⟩)
      · intro T hT T' hT' h
        have h1 := (mem_filter.1 (mem_coe.1 hT)).2
        have h2 := (mem_filter.1 (mem_coe.1 hT')).2
        rw [← insert_erase h1, ← insert_erase h2]
        exact congrArg (insert a) h
    rw [card_powersetCard, Nat.choose_one_right, card_erase_of_mem ha] at hc
    have h6 := cd_eq (G := G) z
    have h7 : ((powersetCard 2 (nbo G z)).filter (fun T => a ∈ T)).card ≤ cd G z - 2 := by omega
    unfold weight
    split_ifs with h
    · refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h7) (markWeight_pos _).le).trans ?_
      obtain ⟨h3, h4⟩ := h
      generalize cd G z = s at h3 h4
      interval_cases s <;> norm_num [markWeight]
    · simp
  · intro J x
    unfold circuitIn
    split_ifs
    · exact le_max_of_le_right (by norm_num)
    · exact le_rfl
  · intro I hI C hC x hx
    obtain ⟨hCL, hCi, hCf⟩ := mem_freeCircuits.1 hC
    have m : ∀ z ∈ C, _ := fun z hz => mark_facts (hCL hz)
    have h2 : ∀ z ∈ C, 2 ≤ (sel G I z).card := fun z hz => (m z hz).2.1.ge
    have hsel := sel_exch hI hx
    have hmult := hCi.mult_eq_two h2 (fun z hz => (m z hz).2.1) hx
    have hx5 : 5 ≤ cd G x := by
      obtain ⟨z, hz, h⟩ := mem_cover.1 hx
      exact ((m z hz).2.2.2.2 x h).1
    have hcond : 5 ≤ cd G x ∧ (sel G (exch G I C) x).card = 2 ∧
        ∀ u ∈ sel G (exch G I C) x, 3 ≤ cd G u ∧ cd G u ≤ 5 ∧ (cd G u = 5 → 8 ≤ cd G x) := by
      rw [hsel]
      refine ⟨hx5, hmult, fun u hu => ?_⟩
      obtain ⟨hu, hxu⟩ := mem_filter.1 hu
      exact ⟨(m u hu).2.2.1, (m u hu).2.2.2.1, ((m u hu).2.2.2.2 x hxu).2.2⟩
    unfold circuitIn
    rw [ite_eq_left hcond]
    have hC2 : (2 : ℝ) ≤ C.card := by exact_mod_cast hCi.two_le h2
    by_cases hs : 90 * C.card ≤ k
    · apply le_max_of_le_left
      have hr : ratio G k (exch G I C) - 1 / 10 ≤ ratio G k I := by
        refine ratio_exchange hD (by omega) (n := C.card) ?_ hs
        rw [← hCi.card_cover h2]
        apply card_le_card
        intro a ha
        obtain ⟨ha, hn⟩ := mem_sdiff.1 ha
        by_contra h
        exact hn (mem_union_left _ (mem_sdiff.2 ⟨ha, h⟩))
      exact div_le_div₀ (price_nonneg _) (price_anti hr) two_pos hC2
    · apply le_max_of_le_right
      push Not at hs
      have hs' : (k : ℝ) < 90 * C.card := by exact_mod_cast hs
      have hk' : (600 : ℝ) ≤ k := by exact_mod_cast hk
      rw [div_le_iff₀ (by linarith)]
      have := price_le (ratio G k I)
      linarith

theorem switch_payments (hD : ∀ v, cd G v ≤ 9) {k : ℕ} (hk : 600 ≤ k) :
    ∑ I ∈ ind G k, ∑ x ∈ ends G I, (singles G I x).card * amount G k I x ≤
      ∑ J ∈ ind G k, ∑ x, ∑ u ∈ sel G J x, switchIn G k J x u := by
  refine switch_transfer k (ends G) (lab G) (oth G) (singles G) (amount G k) (switchIn G k)
    ?_ ?_ ?_ ?_
  · intro I _ x hx
    obtain ⟨h1, h2, h3, _⟩ := lab_spec hx
    exact ⟨h2, h3, (mem_prim.1 h1).1⟩
  · intro I _ x _ v hv
    simpa [singles] using hv
  · intro J x u
    unfold switchIn
    split_ifs
    · exact switched_nonneg (price_nonneg _) _ _
    · exact le_rfl
  · intro I hI x hx v hv
    obtain ⟨h1, h2, h3, _⟩ := lab_spec hx
    have hv' : sel G I v = {x} ∧ v ∉ I ∧ ¬ G.Adj (lab G I x) v := by simpa [singles] using hv
    have hp := mem_prim.1 h1
    have hx5 := (ends_facts hx).2
    have hx5' : (5 : ℝ) ≤ cd G x := by exact_mod_cast hx5
    have hs := sel_switch hI h3 hv'.1
    have hne := switch_ne hI h2 h3 hv'.1
    unfold switchIn
    rw [hs, card_pair hne, ite_eq_left rfl]
    set J := switch I x (oth G I x) (lab G I x) v with hJ
    have hr : ratio G k J - 1 / 10 ≤ ratio G k I := by
      refine ratio_exchange hD (by omega) (n := 2) ?_ (by omega)
      rw [← card_pair h2]
      apply card_le_card
      intro a ha
      obtain ⟨ha, hn⟩ := mem_sdiff.1 ha
      by_contra h
      exact hn (mem_union_left _ (mem_sdiff.2 ⟨ha, h⟩))
    have hpr := price_anti hr
    have h0 := price_nonneg (ratio G k I)
    have hcard : ((nbo G (lab G I x)).card : ℝ) = cd G (lab G I x) - 1 := by
      rw [cd_eq]; push_cast; ring
    rw [hcard]
    unfold amount switched den
    rcases hp.2.2.1 with h | h <;> rw [h]
    · norm_num [hx5]
      exact div_le_div_of_nonneg_right hpr (by linarith)
    · norm_num [hx5]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem direct_payments {k : ℕ} (I : Finset V) :
    ∑ x ∈ ends G I, (multis G I x).card * amount G k I x = ∑ v, directIn G k I v := by
  unfold directIn
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 3
  ext v
  simp

/-! ### The balance at one vertex -/

variable (G)

/-- The contribution of `v`. -/
def gainAt (k : ℕ) (J : Finset V) (v : V) : ℝ :=
  if 2 ≤ (sel G J v).card then
    ∑ a ∈ sel G J v, 1 / (ratio G k J + cd G a) - 1 / (ratio G k J + cd G v) else 0

/-- What a mark receives from its own set. -/
def markAt (k : ℕ) (J : Finset V) (v : V) : ℝ :=
  if v ∈ marks G J then price (ratio G k J) *
    (markWeight (cd G v) - ∑ x ∈ sel G J v, 1 / den (cd G v) (cd G x)) else 0

variable {G}

theorem ratio_nonneg (k : ℕ) (J : Finset V) : 0 ≤ ratio G k J :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem amount_le {k : ℕ} {J : Finset V} {x : V} (hx : x ∈ ends G J) :
    amount G k J x ≤ direct (price (ratio G k J)) (cd G x) := by
  have h5 := (ends_facts hx).2
  have h5' : (5 : ℝ) ≤ cd G x := by exact_mod_cast h5
  unfold amount direct
  rw [ite_eq_left h5]
  exact div_le_div_of_nonneg_left (price_nonneg _) (by linarith) (den_pos h5).2

theorem directIn_le {k : ℕ} {J S : Finset V} {v : V}
    (hS : ∀ x ∈ ends G J, v ∈ multis G J x → x ∈ S) :
    directIn G k J v ≤ ∑ a ∈ S, direct (price (ratio G k J)) (cd G a) := by
  unfold directIn
  refine (sum_le_sum fun x hx => amount_le (mem_filter.1 hx).1).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact hS x h1 h2
  · exact fun x _ _ => direct_nonneg (price_nonneg _) _

theorem mem_multis {I : Finset V} {x v : V} : v ∈ multis G I x ↔ x ∈ sel G I v ∧
    2 ≤ (sel G I v).card ∧ v ∉ marks G I ∧ ¬ G.Adj (lab G I x) v := by simp [multis]

theorem directIn_zero {k : ℕ} {J : Finset V} {v : V} (h : ∀ x, v ∉ multis G J x) :
    directIn G k J v = 0 := by
  unfold directIn
  rw [filter_false_of_mem (fun x _ => h x), sum_empty]

theorem point (hD : ∀ v, cd G v ≤ 9) {k : ℕ} {J : Finset V} (hJ : J ∈ ind G k)
    (hr : ratio G k J < 36) (v : V) :
    1 / 10000 * (((sel G J v).card - 1 : ℕ) : ℝ) ≤ gainAt G k J v + markAt G k J v -
      circuitIn G k J v - ∑ u ∈ sel G J v, switchIn G k J v u - directIn G k J v := by
  have hr0 := ratio_nonneg (G := G) k J
  have hv1 : (sel G J v).card + 1 ≤ cd G v := by
    rw [cd_eq]; exact Nat.succ_le_succ (card_le_card inter_subset_right)
  have ha2 : ∀ a ∈ sel G J v, 2 ≤ cd G a := by
    intro a ha
    rw [cd_eq]
    exact Nat.succ_le_succ (card_pos.2 ⟨v, mem_nbo.2 (mem_sel.1 ha).2.symm⟩)
  rcases lt_trichotomy (sel G J v).card 2 with hc | hc | hc
  · -- at most one hit: all terms vanish
    have h1 : gainAt G k J v = 0 := ite_eq_right (by omega)
    have h2 : markAt G k J v = 0 :=
      ite_eq_right fun h => by have := (mark_facts h).2.1; omega
    have h3 : circuitIn G k J v = 0 := ite_eq_right fun h => by have := h.2.1; omega
    have h4 : ∑ u ∈ sel G J v, switchIn G k J v u = 0 :=
      sum_eq_zero fun u _ => ite_eq_right (by omega)
    have h5 : directIn G k J v = 0 := directIn_zero fun x h => by
      have := (mem_multis.1 h).2.1; omega
    rw [h1, h2, h3, h4, h5, show (sel G J v).card - 1 = 0 by omega]
    simp
  · -- two hits
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 hc
    have haS : a ∈ sel G J v := by rw [he]; simp
    have hbS : b ∈ sel G J v := by rw [he]; simp
    have hg : gainAt G k J v = 1 / (ratio G k J + cd G a) + 1 / (ratio G k J + cd G b) -
        1 / (ratio G k J + cd G v) := by
      unfold gainAt
      rw [ite_eq_left hc.ge, he, sum_pair hab]
    have hvJ : v ∉ J := notMem_of_sel hJ ⟨a, haS⟩
    rw [hc, hg]
    norm_num only [Nat.cast_one, mul_one]
    by_cases hm : v ∈ marks G J
    · have hf := mark_facts hm
      have h2 : markAt G k J v = markGain (price (ratio G k J)) (cd G v) (cd G a) (cd G b) := by
        unfold markAt markGain
        rw [ite_eq_left hm, he, sum_pair hab]; ring
      have h3 : circuitIn G k J v = 0 := ite_eq_right fun h => by
        have ha := h.2.2 a haS
        rcases mem_union.1 hm with hm | hm
        · have := (mem_prim.1 hm).2.2.1; omega
        · have := ((mem_aux.1 hm).2.2.2 a haS).1; omega
      have h4 : ∑ u ∈ sel G J v, switchIn G k J v u = 0 := by
        refine sum_eq_zero fun u hu => ?_
        unfold switchIn switched
        rcases mem_union.1 hm with hm | hm
        · have := (mem_prim.1 hm).2.2.1
          rw [ite_eq_right (by omega : ¬ 5 ≤ cd G v), ite_self]
        · have := ((mem_aux.1 hm).2.2.2 u hu).1
          rw [ite_eq_right (by omega : ¬ cd G u = 3), ite_eq_right (by omega : ¬ cd G u = 4),
            ite_self, ite_self]
      have h5 : directIn G k J v = 0 := directIn_zero fun x h => (mem_multis.1 h).2.2.1 hm
      have ht : PrimType (cd G v) (cd G a) (cd G b) ∨ AuxType (cd G v) (cd G a) (cd G b) := by
        rcases mem_union.1 hm with hm | hm
        · obtain ⟨_, _, h, h'⟩ := mem_prim.1 hm
          exact Or.inl ⟨by omega, h' a haS, h' b hbS⟩
        · obtain ⟨_, _, h, h'⟩ := mem_aux.1 hm
          exact Or.inr ⟨h, (h' a haS).1, (h' b hbS).1⟩
      have := mark_ok hr0 hr hf.2.2.1 ht (hD a) (hD b)
      rw [h2, h3, h4, h5]
      linarith
    · have h2 : markAt G k J v = 0 := ite_eq_right hm
      have hp : ¬ PrimType (cd G v) (cd G a) (cd G b) := by
        rintro ⟨h1, h2, h3⟩
        refine hm (mem_union_left _ (mem_prim.2 ⟨hvJ, hc, by omega, fun x hx => ?_⟩))
        rw [he] at hx
        rcases mem_insert.1 hx with rfl | hx
        · exact h2
        · rw [mem_singleton.1 hx]; exact h3
      have h4 : ∑ u ∈ sel G J v, switchIn G k J v u =
          switched (price (ratio G k J - 1 / 10)) (cd G v) (cd G a) +
          switched (price (ratio G k J - 1 / 10)) (cd G v) (cd G b) := by
        unfold switchIn
        rw [he, sum_pair hab, card_pair hab, ite_eq_left rfl, ite_eq_left rfl]
      have h3 : circuitIn G k J v =
          circuitCost (price (ratio G k J - 1 / 10)) (cd G v) (cd G a) (cd G b) := by
        unfold circuitIn circuitCost
        congr 1
        rw [eq_iff_iff, he]
        unfold CircuitType
        constructor
        · rintro ⟨h1, _, h⟩
          have ha := h a (by simp)
          have hb := h b (by simp)
          exact ⟨h1, ha.1, hb.1, ha.2.1, hb.2.1, fun h => h.elim ha.2.2 hb.2.2⟩
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          refine ⟨h1, card_pair hab, fun u hu => ?_⟩
          rcases mem_insert.1 hu with rfl | hu
          · exact ⟨h2, h4, fun h => h6 (Or.inl h)⟩
          · rw [mem_singleton.1 hu]
            exact ⟨h3, h5, fun h => h6 (Or.inr h)⟩
      rw [h2, h3, h4]
      by_cases hx : AuxType (cd G v) (cd G a) (cd G b)
      · -- one of the two hits is not an end of a primary mark
        obtain ⟨x5, xa, xb⟩ := hx
        have s0 (t : ℝ) (x : ℕ) (hx : 8 ≤ x) : switched t (cd G v) x = 0 := by
          unfold switched
          rw [ite_eq_right (by omega : ¬ x = 3), ite_eq_right (by omega : ¬ x = 4), ite_self]
        have c0 (t : ℝ) : circuitCost t (cd G v) (cd G a) (cd G b) = 0 :=
          ite_eq_right fun h => by have := h.2.2.2.1; omega
        rw [s0 _ _ xa, s0 _ _ xb, c0]
        have ok := active_ok hr0 hr ⟨x5, xa, xb⟩ (hD a) (hD b)
        have hdir : directIn G k J v ≤ max (direct (price (ratio G k J)) (cd G a))
            (direct (price (ratio G k J)) (cd G b)) := by
          have hn : a ∉ ends G J ∨ b ∉ ends G J := by
            by_contra h
            push Not at h
            refine hm (mem_union_right _ (mem_aux.2 ⟨hvJ, hc, x5, fun x hx => ?_⟩))
            rw [he] at hx
            rcases mem_insert.1 hx with rfl | hx
            · exact ⟨xa, h.1⟩
            · rw [mem_singleton.1 hx]; exact ⟨xb, h.2⟩
          rcases hn with hn | hn
          · refine (directIn_le (S := {b}) fun x hx hv => ?_).trans
              (by rw [sum_singleton]; exact le_max_right _ _)
            have := (mem_multis.1 hv).1
            rw [he] at this
            rcases mem_insert.1 this with rfl | h
            · exact absurd hx hn
            · exact h
          · refine (directIn_le (S := {a}) fun x hx hv => ?_).trans
              (by rw [sum_singleton]; exact le_max_left _ _)
            have := (mem_multis.1 hv).1
            rw [he] at this
            rcases mem_insert.1 this with rfl | h
            · exact mem_singleton_self _
            · exact absurd (mem_singleton.1 h ▸ hx) hn
        linarith
      · have ok := other_ok hr0 hr (by omega) (hD v) (ha2 a haS) (hD a) (ha2 b hbS) (hD b) hp hx
        have hdir : directIn G k J v ≤ direct (price (ratio G k J)) (cd G a) +
            direct (price (ratio G k J)) (cd G b) := by
          rw [← sum_pair (f := fun x => direct (price (ratio G k J)) (cd G x)) hab, ← he]
          exact directIn_le fun x _ hv => (mem_multis.1 hv).1
        linarith
  · -- at least three hits
    have h1 : gainAt G k J v = ∑ a ∈ sel G J v, 1 / (ratio G k J + cd G a) -
      1 / (ratio G k J + cd G v) := ite_eq_left (by omega)
    have h2 : markAt G k J v = 0 :=
      ite_eq_right fun h => by have := (mark_facts h).2.1; omega
    have h3 : circuitIn G k J v = 0 := ite_eq_right fun h => by have := h.2.1; omega
    have h4 : ∑ u ∈ sel G J v, switchIn G k J v u = 0 :=
      sum_eq_zero fun u _ => ite_eq_right (by omega)
    have h5 : directIn G k J v ≤ ∑ a ∈ sel G J v, direct (price (ratio G k J)) (cd G a) :=
      directIn_le fun x _ hv => (mem_multis.1 hv).1
    have ok := fun a ha => many_ok (s := cd G v) hr0 hr (by omega) (ha2 a ha) (hD a)
    set n := (sel G J v).card with hn
    set f : V → ℝ := fun a => 1 / (ratio G k J + cd G a) - direct (price (ratio G k J)) (cd G a)
      with hf
    set L := 1 / (ratio G k J + cd G v) with hL
    set m : ℝ := max (1 / 10000) ((L + 2 / 10000) / 3) with hm
    have low : (n : ℝ) * m ≤ ∑ a ∈ sel G J v, f a := by
      rw [hn, ← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun a ha => max_le (ok a ha).1 ?_
      have := (ok a ha).2
      simp only [hf]; linarith
    have hsum : ∑ a ∈ sel G J v, f a = ∑ a ∈ sel G J v, 1 / (ratio G k J + cd G a) -
        ∑ a ∈ sel G J v, direct (price (ratio G k J)) (cd G a) := sum_sub_distrib ..
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hc
    have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have m1 : 1 / 10000 ≤ m := le_max_left _ _
    have m2 : (L + 2 / 10000) / 3 ≤ m := le_max_right _ _
    have m3 : ((n : ℝ) - 3) * (1 / 10000) ≤ (n - 3) * m :=
      mul_le_mul_of_nonneg_left m1 (by linarith)
    rw [h1, h2, h3, h4, hn1]
    nlinarith

/-- **The overlap inequality** for closed degrees at most nine. -/
theorem overlap (hD : ∀ v, cd G v ≤ 9) {k : ℕ} (hk : 600 ≤ k)
    (hr : ∀ I ∈ ind G k, ratio G k I < 36) :
    1 / 10000 * ∑ I ∈ ind G k, ∑ v, (((sel G I v).card - 1 : ℕ) : ℝ) ≤
      ∑ I ∈ ind G k, ∑ v, gainAt G k I v := by
  have pay := sum_le_sum fun I hI => payments (G := G) (k := k) (I := I) hI
  have circ := circuit_payments hD hk
  have sw := switch_payments hD hk
  have pt := sum_le_sum fun I (hI : I ∈ ind G k) =>
    sum_le_sum fun v (_ : v ∈ univ) => point hD hI (hr I hI) v
  have hm (I : Finset V) : ∑ v, markAt G k I v = ∑ z ∈ marks G I, price (ratio G k I) *
      (markWeight (cd G z) - ∑ x ∈ sel G I z, 1 / den (cd G z) (cd G x)) := by
    unfold markAt
    rw [← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  simp only [sum_add_distrib, sum_sub_distrib, hm, ← mul_sum, direct_payments] at pay pt
  linarith

end FixedSize
