import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Circuits of a family of finite sets

Each label `z` has a finite set `V z`. A circuit is a nonempty set `C` of labels which is minimal
with `|⋃ V z| ≤ |C|`. For sets of size two these are the cycles of a multigraph.
A set `L` of labels contains at least `|L| - |⋃ V z|` circuits, and there is a weighted version in
which circuits must avoid prescribed conflicts.
-/

open Finset
open scoped Classical

noncomputable section

namespace FixedSize

variable {L X : Type*} (V : L → Finset X)

/-- The union of the sets of the labels in `S`. -/
def cover (S : Finset L) : Finset X := S.biUnion V

/-- Nonempty and minimal under inclusion with `|cover C| ≤ |C|`. -/
def IsCircuit (C : Finset L) : Prop :=
  C.Nonempty ∧ (cover V C).card ≤ C.card ∧
    ∀ P ⊂ C, P.Nonempty → P.card < (cover V P).card

def circuits (S : Finset L) : Finset (Finset L) := S.powerset.filter (IsCircuit V)

variable {V}

theorem cover_mono {S T : Finset L} (h : S ⊆ T) : cover V S ⊆ cover V T :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem mem_cover {S : Finset L} {x : X} : x ∈ cover V S ↔ ∃ z ∈ S, x ∈ V z := mem_biUnion

theorem mem_circuits {S C : Finset L} : C ∈ circuits V S ↔ C ⊆ S ∧ IsCircuit V C := by
  simp [circuits]

theorem circuits_mono {S T : Finset L} (h : S ⊆ T) : circuits V S ⊆ circuits V T := by
  intro C hC
  rw [mem_circuits] at hC ⊢
  exact ⟨hC.1.trans h, hC.2⟩

/-- Among nonempty sets with small cover there is a circuit. -/
theorem exists_circuit (S : Finset L) (hS : S.Nonempty) (h : (cover V S).card ≤ S.card) :
    ∃ C ⊆ S, IsCircuit V C := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hm : ∀ P ⊂ S, P.Nonempty → P.card < (cover V P).card
    · exact ⟨S, Subset.rfl, hS, h, hm⟩
    · push Not at hm
      obtain ⟨P, hP, hn, hc⟩ := hm
      obtain ⟨C, hC, hi⟩ := ih P hP hn hc
      exact ⟨C, hC.trans hP.subset, hi⟩

/-- A set of labels contains at least `|S| - |cover S|` circuits. -/
theorem card_le_circuits (S : Finset L) :
    S.card ≤ (circuits V S).card + (cover V S).card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : S.card ≤ (cover V S).card
    · omega
    · push Not at h
      obtain ⟨C, hC, hi⟩ := exists_circuit (V := V) S (card_pos.mp (by omega)) h.le
      obtain ⟨z, hz⟩ := hi.1
      have h1 := ih (S.erase z) (erase_ssubset (hC hz))
      have h2 : (cover V (S.erase z)).card ≤ (cover V S).card :=
        card_le_card (cover_mono (erase_subset _ _))
      have h3 : (circuits V (S.erase z)).card < (circuits V S).card := by
        apply card_lt_card
        refine ⟨circuits_mono (erase_subset _ _), fun hs => ?_⟩
        have := hs (mem_circuits.2 ⟨hC, hi⟩)
        exact notMem_erase z S ((mem_circuits.1 this).1 hz)
      have h4 := card_erase_add_one (hC hz)
      omega

namespace IsCircuit

variable {C : Finset L} (hC : IsCircuit V C) (h2 : ∀ z ∈ C, 2 ≤ (V z).card)
include hC h2

theorem two_le : 2 ≤ C.card := by
  obtain ⟨z, hz⟩ := hC.1
  have h1 : (V z).card ≤ (cover V C).card :=
    card_le_card (fun x hx => mem_cover.2 ⟨z, hz, hx⟩)
  have := h2 z hz
  have := hC.2.1
  omega

theorem cover_erase {z : L} (hz : z ∈ C) :
    cover V (C.erase z) = cover V C ∧ (cover V C).card = C.card := by
  have h1 := hC.two_le h2
  have h3 := card_erase_add_one hz
  have h4 := hC.2.2 (C.erase z) (erase_ssubset hz) (card_pos.1 (by omega))
  have h5 : (cover V (C.erase z)).card ≤ (cover V C).card :=
    card_le_card (cover_mono (erase_subset _ _))
  have h6 := hC.2.1
  exact ⟨eq_of_subset_of_card_le (cover_mono (erase_subset _ _)) (by omega), by omega⟩

theorem card_cover : (cover V C).card = C.card :=
  let ⟨_, hz⟩ := hC.1
  (hC.cover_erase h2 hz).2

/-- Every covered element lies in at least two of the sets. -/
theorem two_le_mult {x : X} (hx : x ∈ cover V C) : 2 ≤ (C.filter (fun z => x ∈ V z)).card := by
  obtain ⟨z, hz, hxz⟩ := mem_cover.1 hx
  rw [← (hC.cover_erase h2 hz).1] at hx
  obtain ⟨y, hy, hxy⟩ := mem_cover.1 hx
  rw [mem_erase] at hy
  exact one_lt_card.2 ⟨y, by simp [hy.2, hxy], z, by simp [hz, hxz], hy.1⟩

/-- A circuit is connected. -/
theorem connected {P : Finset L} (hP : P ⊆ C) (hn : P.Nonempty)
    (hd : Disjoint (cover V P) (cover V (C \ P))) : P = C := by
  by_contra hne
  have hs : P ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨hP, hne⟩
  have hn' : (C \ P).Nonempty := sdiff_nonempty.2 hs.2
  have hs' : C \ P ⊂ C := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    obtain ⟨z, hz⟩ := hn
    exact (mem_sdiff.1 (h (hP hz))).2 hz
  have a := hC.2.2 P hs hn
  have b := hC.2.2 _ hs' hn'
  have c : (cover V P).card + (cover V (C \ P)).card ≤ (cover V C).card := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (cover_mono hP) (cover_mono sdiff_subset))
  have d := card_sdiff_add_card_eq_card hP
  have := hC.2.1
  omega

/-- If all sets have two elements, a covered element lies in exactly two of them. -/
theorem mult_eq_two (h2' : ∀ z ∈ C, (V z).card = 2) {x : X} (hx : x ∈ cover V C) :
    (C.filter (fun z => x ∈ V z)).card = 2 := by
  have hs : ∑ y ∈ cover V C, (C.filter (fun z => y ∈ V z)).card = ∑ y ∈ cover V C, 2 := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := cover V C) (t := C) (fun y z => y ∈ V z)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this, sum_const, hC.card_cover h2, smul_eq_mul, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    rw [← h2' z hz]
    congr 1
    ext y
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hy => mem_cover.2 ⟨z, hz, hy⟩
  exact ((sum_eq_sum_iff_of_le (fun y hy => hC.two_le_mult h2 hy)).1 hs.symm x hx).symm

end IsCircuit

/-! ### Conflicts -/

variable (V) (conf : L → L → Prop)

def Free (C : Finset L) : Prop := ∀ y ∈ C, ∀ z ∈ C, ¬ conf y z

/-- Circuits without a conflict. -/
def freeCircuits (S : Finset L) : Finset (Finset L) := (circuits V S).filter (Free conf)

variable {V conf}

theorem mem_freeCircuits {S C : Finset L} :
    C ∈ freeCircuits V conf S ↔ C ⊆ S ∧ IsCircuit V C ∧ Free conf C := by
  simp [freeCircuits, mem_circuits, and_assoc]

theorem freeCircuits_erase (S : Finset L) (z : L) :
    freeCircuits V conf (S.erase z) = (freeCircuits V conf S).filter (fun C => z ∉ C) := by
  ext C
  simp only [mem_filter, mem_freeCircuits, subset_erase]
  tauto

theorem sum_freeCircuits_erase (S : Finset L) (z : L) (f : Finset L → ℝ) :
    ∑ C ∈ freeCircuits V conf (S.erase z), f C =
      ∑ C ∈ freeCircuits V conf S, if z ∈ C then 0 else f C := by
  rw [freeCircuits_erase, sum_filter]
  exact sum_congr rfl fun C _ => by by_cases h : z ∈ C <;> simp [h]

theorem prod_update_of_mem {C : Finset L} {z : L} (hz : z ∈ C) (w : L → ℝ) (t : ℝ) :
    ∏ y ∈ C, Function.update w z t y = t * ∏ y ∈ C.erase z, w y := by
  rw [← mul_prod_erase C _ hz, Function.update_self]
  congr 1
  exact prod_congr rfl fun y hy => Function.update_of_ne (ne_of_mem_erase hy) _ _

theorem prod_update_of_notMem {C : Finset L} {z : L} (hz : z ∉ C) (w : L → ℝ) (t : ℝ) :
    ∏ y ∈ C, Function.update w z t y = ∏ y ∈ C, w y :=
  prod_congr rfl fun y hy => Function.update_of_ne (by rintro rfl; exact hz hy) _ _

theorem sum_update_of_mem' {S : Finset L} {z : L} (hz : z ∈ S) (w : L → ℝ) (t : ℝ) :
    ∑ y ∈ S, Function.update w z t y = ∑ y ∈ S, w y - w z + t := by
  rw [← add_sum_erase S _ hz, ← add_sum_erase S w hz, Function.update_self]
  have : ∑ y ∈ S.erase z, Function.update w z t y = ∑ y ∈ S.erase z, w y :=
    sum_congr rfl fun y hy => Function.update_of_ne (ne_of_mem_erase hy) _ _
  rw [this]; ring

/-- The weighted form of `card_le_circuits`. A label with `d` conflicts has weight at most
`2^(-d)`. -/
theorem weighted_circuits (hs : ∀ y z, conf y z → conf z y) (hr : ∀ z, ¬ conf z z)
    (S : Finset L) (w : L → ℝ)
    (h0 : ∀ z ∈ S, 0 ≤ w z)
    (h1 : ∀ z ∈ S, w z * 2 ^ (S.filter (conf z)).card ≤ 1) :
    ∑ z ∈ S, w z - (cover V S).card ≤ ∑ C ∈ freeCircuits V conf S, ∏ z ∈ C, w z := by
  induction hn : S.card using Nat.strong_induction_on generalizing S w with
  | _ n ihn =>
  induction hm : (S.filter (fun z => w z ≠ 1)).card using Nat.strong_induction_on
    generalizing w with
  | _ m ihm =>
  have cov (z : L) : ((cover V (S.erase z)).card : ℝ) ≤ (cover V S).card :=
    Nat.cast_le.2 (card_le_card (cover_mono (erase_subset _ _)))
  by_cases hf : Free conf S
  · have hw : ∀ z ∈ S, w z ≤ 1 := fun z hz => by
      have h := h1 z hz
      rwa [filter_false_of_mem (fun y hy => hf z hz y hy), card_empty, pow_zero, mul_one] at h
    by_cases ha : ∀ z ∈ S, w z = 1
    · have e1 : ∑ z ∈ S, w z = S.card := by rw [sum_congr rfl ha]; simp
      have e2 : ∑ C ∈ freeCircuits V conf S, ∏ z ∈ C, w z = (circuits V S).card := by
        have : freeCircuits V conf S = circuits V S := by
          apply filter_true_of_mem
          intro C hC y hy z hz
          have := (mem_circuits.1 hC).1
          exact hf y (this hy) z (this hz)
        rw [this, sum_congr rfl (fun C hC => prod_congr rfl
          (fun z hz => ha z ((mem_circuits.1 hC).1 hz)))]
        simp
      rw [e1, e2, sub_le_iff_le_add]
      exact_mod_cast card_le_circuits (V := V) S
    · push Not at ha
      obtain ⟨z, hz, hz1⟩ := ha
      have A := ihn (S.erase z).card (hn ▸ card_erase_lt_of_mem hz) (S.erase z) w
        (fun y hy => h0 y (mem_of_mem_erase hy)) (fun y hy => by
          rw [filter_false_of_mem (fun x hx =>
            hf y (mem_of_mem_erase hy) x (mem_of_mem_erase hx))]
          simpa using hw y (mem_of_mem_erase hy)) rfl
      have hlt : (S.filter (fun y => Function.update w z 1 y ≠ 1)).card < m := by
        rw [← hm]
        apply card_lt_card
        refine ⟨fun y hy => ?_, fun h => ?_⟩
        · simp only [mem_filter] at hy ⊢
          refine ⟨hy.1, ?_⟩
          by_cases e : y = z
          · subst e; exact absurd (Function.update_self ..) hy.2
          · rw [Function.update_of_ne e] at hy; exact hy.2
        · have := h (mem_filter.2 ⟨hz, hz1⟩)
          exact (mem_filter.1 this).2 (Function.update_self ..)
      have B := ihm _ hlt (Function.update w z 1) (fun y hy => by
          by_cases e : y = z
          · subst e; rw [Function.update_self]; exact zero_le_one
          · rw [Function.update_of_ne e]; exact h0 y hy) (fun y hy => by
          rw [filter_false_of_mem (fun x hx => hf y hy x hx), card_empty, pow_zero, mul_one]
          by_cases e : y = z
          · subst e; rw [Function.update_self]
          · rw [Function.update_of_ne e]; exact hw y hy) rfl
      rw [sum_freeCircuits_erase, sum_erase_eq_sub hz] at A
      rw [sum_update_of_mem' hz] at B
      have key : ∑ C ∈ freeCircuits V conf S, ∏ y ∈ C, w y =
          (1 - w z) * (∑ C ∈ freeCircuits V conf S, if z ∈ C then 0 else ∏ y ∈ C, w y) +
          w z * ∑ C ∈ freeCircuits V conf S, ∏ y ∈ C, Function.update w z 1 y := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun C _ => ?_
        by_cases hzC : z ∈ C
        · rw [prod_update_of_mem hzC, ite_eq_left hzC, ← mul_prod_erase C w hzC]; ring
        · rw [prod_update_of_notMem hzC, ite_eq_right hzC]; ring
      rw [key]
      have a := mul_le_mul_of_nonneg_left A (sub_nonneg.2 (hw z hz))
      have b := mul_le_mul_of_nonneg_left B (h0 z hz)
      have c := mul_le_mul_of_nonneg_left (cov z) (sub_nonneg.2 (hw z hz))
      nlinarith
  · unfold Free at hf
    push Not at hf
    obtain ⟨y, hy, z, hz, hyz⟩ := hf
    -- the same statement after deleting `b` and doubling the weight of `a`
    have half (a b : L) (ha : a ∈ S) (hb : b ∈ S) (hab : conf a b) (hne : a ≠ b) :
        (∑ x ∈ S, w x - w b + w a) - (cover V S).card ≤
        ∑ C ∈ freeCircuits V conf S,
          if b ∈ C then 0 else ∏ x ∈ C, Function.update w a (2 * w a) x := by
      have := ihn (S.erase b).card (hn ▸ card_erase_lt_of_mem hb) (S.erase b)
        (Function.update w a (2 * w a)) (fun x hx => by
          by_cases e : x = a
          · subst e; rw [Function.update_self]; linarith [h0 x ha]
          · rw [Function.update_of_ne e]; exact h0 x (mem_of_mem_erase hx)) (fun x hx => by
          have hxS := mem_of_mem_erase hx
          by_cases e : x = a
          · subst e
            rw [Function.update_self]
            have hc : ((S.erase b).filter (conf x)).card + 1 = (S.filter (conf x)).card := by
              rw [filter_erase, card_erase_add_one (mem_filter.2 ⟨hb, hab⟩)]
            have := h1 x hxS
            rw [← hc, pow_succ] at this
            linarith
          · rw [Function.update_of_ne e]
            refine le_trans (mul_le_mul_of_nonneg_left ?_ (h0 x hxS)) (h1 x hxS)
            exact pow_le_pow_right₀ one_le_two
              (card_le_card (filter_subset_filter _ (erase_subset _ _)))) rfl
      rw [sum_freeCircuits_erase, sum_update_of_mem' (mem_erase.2 ⟨hne, ha⟩),
        sum_erase_eq_sub hb] at this
      linarith [cov b]
    have hne : y ≠ z := fun e => hr y (by subst e; exact hyz)
    · have A := half y z hy hz hyz hne
      have B := half z y hz hy (hs _ _ hyz) (Ne.symm hne)
      have key : ∑ C ∈ freeCircuits V conf S, ∏ x ∈ C, w x =
          ((∑ C ∈ freeCircuits V conf S,
            if z ∈ C then 0 else ∏ x ∈ C, Function.update w y (2 * w y) x) +
          ∑ C ∈ freeCircuits V conf S,
            if y ∈ C then 0 else ∏ x ∈ C, Function.update w z (2 * w z) x) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun C hC => ?_
        have hfr := (mem_freeCircuits.1 hC).2.2
        by_cases hyC : y ∈ C
        · have hzC : z ∉ C := fun h => hfr y hyC z h hyz
          rw [ite_eq_right hzC, ite_eq_left hyC, prod_update_of_mem hyC, ← mul_prod_erase C w hyC]; ring
        · by_cases hzC : z ∈ C
          · rw [ite_eq_left hzC, ite_eq_right hyC, prod_update_of_mem hzC, ← mul_prod_erase C w hzC]; ring
          · rw [ite_eq_right hzC, ite_eq_right hyC, prod_update_of_notMem hyC, prod_update_of_notMem hzC]; ring
      rw [key]
      linarith

end FixedSize
