import FixedNine.Cone
import FixedNine.Rank

/-!
# Marked independent sets

The numbers of independent sets inside `U`, divided by `D ^ k`, lie in the cone with exponent
`|U| / D`. With `B` a set of excluded vertices the numbers of independent sets that contain given
vertices and avoid `B` lie in the cone with exponent `(|U| - |B|) / D`.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Cone

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Independent `k`-sets inside `U` that contain `S` and avoid `B`. -/
def mkF (U S B : Finset V) (k : ℕ) : Finset (Finset V) :=
  (ind G k).filter fun I => I ⊆ U ∧ S ⊆ I ∧ Disjoint I B

def mk (D : ℕ) (U S B : Finset V) (k : ℕ) : ℝ := (mkF G U S B k).card / (D : ℝ) ^ k

variable {G}

theorem mk_eq_shift {U S B : Finset V} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (hU : S ⊆ U)
    (hB : Disjoint S B) (k : ℕ) : (mkF G U S B (k + S.card)).card =
      (mkF G ((U.filter fun x => ∀ s ∈ S, x ∉ nb G s) \ B) ∅ ∅ k).card := by
  refine card_bij' (fun I _ => I \ S) (fun J _ => J ∪ S) ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hI
    obtain ⟨hi, hc⟩ := mem_ind.1 h1
    refine mem_filter.2 ⟨mem_ind.2 ⟨fun a ha b hb => hi a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1,
      by rw [card_sdiff_of_subset h3, hc]; omega⟩, ?_, empty_subset _, disjoint_empty_right _⟩
    intro x hx
    obtain ⟨hx, hxS⟩ := mem_sdiff.1 hx
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨h2 hx, fun s hs hn => ?_⟩, disjoint_left.1 h4 hx⟩
    rcases mem_nb.1 hn with rfl | h
    · exact hxS hs
    · exact hi _ (h3 hs) _ hx h
  · intro J hJ
    obtain ⟨h1, h2, _, _⟩ := mem_filter.1 hJ
    obtain ⟨hi, hc⟩ := mem_ind.1 h1
    have far : ∀ x ∈ J, ∀ s ∈ S, x ∉ nb G s := fun x hx =>
      (mem_filter.1 (mem_sdiff.1 (h2 hx)).1).2
    have hd : Disjoint J S := disjoint_left.2 fun x hx hs => far x hx x hs (self_mem_nb G x)
    refine mem_filter.2 ⟨mem_ind.2 ⟨?_, by rw [card_union_of_disjoint hd, hc]⟩, ?_, subset_union_right,
      ?_⟩
    · intro a ha b hb
      rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
      · exact hi a ha b hb
      · exact fun h => far a ha b hb (mem_nb.2 (Or.inr h.symm))
      · exact fun h => far b hb a ha (mem_nb.2 (Or.inr h))
      · exact hS a ha b hb
    · exact union_subset (fun x hx => (mem_filter.1 (mem_sdiff.1 (h2 hx)).1).1) hU
    · exact disjoint_union_left.2 ⟨disjoint_left.2 fun x hx => (mem_sdiff.1 (h2 hx)).2, hB⟩
  · intro I hI
    exact sdiff_union_of_subset (mem_filter.1 hI).2.2.1
  · intro J hJ
    obtain ⟨h1, h2, _, _⟩ := mem_filter.1 hJ
    refine union_sdiff_cancel_right (disjoint_left.2 fun x hx hs => ?_)
    exact (mem_filter.1 (mem_sdiff.1 (h2 hx)).1).2 x hs (self_mem_nb G x)

theorem mk_zero {U S B : Finset V} (h : ¬ ((∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) ∧ S ⊆ U ∧ Disjoint S B))
    (D k : ℕ) : mk G D U S B k = 0 := by
  have : mkF G U S B k = ∅ := by
    refine filter_false_of_mem fun I hI hc => h ⟨fun a ha b hb => ?_, hc.2.1.trans hc.1,
      disjoint_of_subset_left hc.2.1 hc.2.2⟩
    exact (mem_ind.1 hI).1 a (hc.2.1 ha) b (hc.2.1 hb)
  simp [mk, this]

theorem mk_small {U S B : Finset V} {D k : ℕ} (h : k < S.card) : mk G D U S B k = 0 := by
  have : mkF G U S B k = ∅ := by
    refine filter_false_of_mem fun I hI hc => ?_
    have := card_le_card hc.2.1
    rw [(mem_ind.1 hI).2] at this; omega
  simp [mk, this]

theorem shift_iter {m : ℕ} {E : ℝ} {A : ℕ → ℝ} (h : Cn m E A) (n : ℕ) :
    Cn m (E + n) (sh^[n] A) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := ih.shift
    rwa [show E + ((n + 1 : ℕ) : ℝ) = E + n + 1 by push_cast; ring]

theorem sh_iter (A : ℕ → ℝ) (n k : ℕ) : sh^[n] A k = if k < n then 0 else A (k - n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero => simp [sh]
    | succ k => simp only [sh, ih]; simp

section

variable {D : ℕ} (hD0 : 0 < D) (hD : ∀ v, cd G v ≤ D)
include hD0 hD

theorem mk_cn {m : ℕ} (h : ∀ U, Cn m ((U.card : ℝ) / D) (mk G D U ∅ ∅)) (U S B : Finset V) :
    Cn m (((U.card : ℝ) - B.card) / D) (mk G D U S B) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  by_cases hc : (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) ∧ S ⊆ U ∧ Disjoint S B
  swap
  · have : mk G D U S B = fun _ => 0 := funext fun k => mk_zero hc D k
    rw [this]; exact Cn.zero _ _
  obtain ⟨h1, h2, h3⟩ := hc
  set T := (U.filter fun x => ∀ s ∈ S, x ∉ nb G s) \ B with hT
  have e : mk G D U S B = fun k => 1 / (D : ℝ) ^ S.card * sh^[S.card] (mk G D T ∅ ∅) k := by
    funext k
    rw [sh_iter]
    split_ifs with hk
    · rw [mk_small hk, mul_zero]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
      rw [Nat.add_sub_cancel_left]
      have := mk_eq_shift h1 h2 h3 d
      rw [add_comm d, ← hT] at this
      simp only [mk]
      rw [this, pow_add]
      field_simp
  rw [e]
  refine Cn.smul (by positivity) ((shift_iter (h T) S.card).lower ?_)
  have cover : U ⊆ T ∪ (B ∪ S.biUnion (nb G)) := by
    intro x hx
    by_cases hB : x ∈ B
    · exact mem_union_right _ (mem_union_left _ hB)
    by_cases hS : ∃ s ∈ S, x ∈ nb G s
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 hS))
    · push Not at hS
      exact mem_union_left _ (mem_sdiff.2 ⟨mem_filter.2 ⟨hx, hS⟩, hB⟩)
  have c1 := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have c2 : (S.biUnion (nb G)).card ≤ S.card * D :=
    card_biUnion_le.trans ((sum_le_card_nsmul S _ D fun s _ => hD s).trans (by simp))
  have c3 : (U.card : ℝ) ≤ T.card + (B.card + S.card * D) := by exact_mod_cast (by omega)
  rw [div_le_iff₀ hD']
  have : ((T.card : ℝ) / D + S.card) * D = T.card + S.card * D := by field_simp
  rw [this]; linarith

end

/-! ### The first hits -/

variable (e : V → ℕ) (he : Function.Injective e)
include he

theorem first_count (H : Finset V) :
    ∑ i ∈ H, ∑ j ∈ H, (if e i < e j ∧ ∀ a ∈ H, ¬ e a < e i then (1 : ℝ) else 0) =
      ((H.card - 1 : ℕ) : ℝ) := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨p, hp, hmin⟩ := exists_min_image H e hne
  rw [sum_eq_single_of_mem p hp]
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [← card_erase_of_mem hp]
    congr 1
    ext j
    rw [mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨fun h => by rw [h] at h2; exact lt_irrefl _ h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, lt_of_le_of_ne (hmin j h2) fun h => h1 (he h).symm, fun a ha => not_lt.2 (hmin a ha)⟩
  · intro i hi hne'
    refine sum_eq_zero fun j _ => ite_eq_right fun h => h.2 p hp ?_
    exact lt_of_le_of_ne (hmin i hi) fun h => hne' (he h).symm

theorem two_sum (H : Finset V) (f : V → ℝ) (c : ℝ) :
    ∑ i ∈ H, ∑ j ∈ H, (if e i < e j ∧ ∀ a ∈ H, e a < e j → a = i then
      (f i + f j - c + ∑ a ∈ H, if e j < e a then f a else 0) else 0) =
      if 2 ≤ H.card then ∑ a ∈ H, f a - c else 0 := by
  split_ifs with h2
  · obtain ⟨p, hp, hmin⟩ := exists_min_image H e (card_pos.1 (by omega))
    obtain ⟨q, hq, hmin'⟩ := exists_min_image (H.erase p) e
      (card_pos.1 (by rw [card_erase_of_mem hp]; omega))
    obtain ⟨hqp, hqH⟩ := mem_erase.1 hq
    have hpq : e p < e q := lt_of_le_of_ne (hmin q hqH) fun h => hqp (he h).symm
    have uniq : ∀ i ∈ H, ∀ j ∈ H, (e i < e j ∧ ∀ a ∈ H, e a < e j → a = i) → i = p ∧ j = q := by
      rintro i hi j hj ⟨h1, h3⟩
      have hpj : e p < e j := lt_of_le_of_lt (hmin i hi) h1
      have ip := h3 p hp hpj
      refine ⟨ip.symm, ?_⟩
      by_contra hne
      have hjp : j ≠ p := fun h => by rw [h] at hpj; exact lt_irrefl _ hpj
      have := lt_of_le_of_ne (hmin' j (mem_erase.2 ⟨hjp, hj⟩)) fun h => hne (he h).symm
      exact hqp ((h3 q hqH this).trans ip.symm)
    rw [sum_eq_single_of_mem p hp, sum_eq_single_of_mem q hqH]
    · have ok : e p < e q ∧ ∀ a ∈ H, e a < e q → a = p := ⟨hpq, fun a ha h => by
        by_contra hne; exact absurd (hmin' a (mem_erase.2 ⟨hne, ha⟩)) (not_le.2 h)⟩
      rw [ite_eq_left ok, ← add_sum_erase H f hp, ← add_sum_erase _ f hq]
      have : ∑ a ∈ H, (if e q < e a then f a else 0) = ∑ a ∈ (H.erase p).erase q, f a := by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext a
        rw [mem_filter, mem_erase, mem_erase]
        constructor
        · rintro ⟨h1, h3⟩
          exact ⟨fun h => by rw [h] at h3; exact lt_irrefl _ h3,
            fun h => by rw [h] at h3; exact lt_asymm h3 hpq, h1⟩
        · rintro ⟨h1, h3, h4⟩
          exact ⟨h4, lt_of_le_of_ne (hmin' a (mem_erase.2 ⟨h3, h4⟩)) fun h => h1 (he h).symm⟩
      rw [this]; ring
    · exact fun j hj hne => ite_eq_right fun h => hne (uniq p hp j hj h).2
    · exact fun i hi hne => sum_eq_zero fun j hj => ite_eq_right fun h => hne (uniq i hi j hj h).1
  · refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ite_eq_right fun h => h2 ?_
    have : ({i, j} : Finset V) ⊆ H := insert_subset hi (singleton_subset_iff.2 hj)
    have := card_le_card this
    rwa [card_pair fun h' => by rw [h'] at h; exact lt_irrefl _ h.1] at this

omit he in
theorem sum_mk {τ : Type*} [Fintype τ] (D : ℕ) (U : Finset V) (c : τ → ℝ) (S B : τ → Finset V) (k : ℕ) :
    ∑ t, c t * mk G D U (S t) (B t) k = (∑ I ∈ ind G k, ∑ t,
      c t * if I ⊆ U ∧ S t ⊆ I ∧ Disjoint I (B t) then (1 : ℝ) else 0) / (D : ℝ) ^ k := by
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, mul_div_assoc, mk, mkF, card_filter]
  push_cast; rfl

omit he in
theorem pair_ind {H N I : Finset V} (hH : H = I ∩ N) (g : V → V → ℝ) (P : V → V → Prop)
    [∀ i j, Decidable (P i j)] :
    ∑ i, ∑ j, (if i ∈ N ∧ j ∈ N ∧ i ∈ I ∧ j ∈ I ∧ P i j then g i j else 0) =
      ∑ i ∈ H, ∑ j ∈ H, if P i j then g i j else 0 := by
  subst hH
  rw [← sum_subset (subset_univ (I ∩ N))]
  · refine sum_congr rfl fun i hi => ?_
    rw [← sum_subset (subset_univ (I ∩ N))]
    · refine sum_congr rfl fun j hj => ?_
      have := mem_inter.1 hi; have := mem_inter.1 hj
      simp [*]
    · intro j _ hj
      exact ite_eq_right fun h => hj (mem_inter.2 ⟨h.2.2.2.1, h.2.1⟩)
  · intro i _ hi
    exact sum_eq_zero fun j _ => ite_eq_right fun h => hi (mem_inter.2 ⟨h.2.2.1, h.1⟩)

/-- One step of the expansion, for one set. -/
theorem deficit (D : ℕ) {U I : Finset V} (hIU : I ⊆ U) :
    ((U.filter fun z => Disjoint I (nb G z)).card : ℝ) - U.card + I.card * D =
      (∑ i, (if i ∈ U then ((D : ℝ) - (U.filter fun z => i ∈ nb G z).card) else 0) *
        if I ⊆ U ∧ {i} ⊆ I ∧ Disjoint I ∅ then (1 : ℝ) else 0) +
      ∑ t : V × V × V, (if t.1 ∈ U ∧ t.2.1 ∈ nb G t.1 ∧ t.2.2 ∈ nb G t.1 ∧ e t.2.1 < e t.2.2
        then (1 : ℝ) else 0) * if I ⊆ U ∧ {t.2.1, t.2.2} ⊆ I ∧
          Disjoint I ((nb G t.1).filter fun a => e a < e t.2.1) then (1 : ℝ) else 0 := by
  have s1 : ∑ i, (if i ∈ U then ((D : ℝ) - (U.filter fun z => i ∈ nb G z).card) else 0) *
      (if I ⊆ U ∧ {i} ⊆ I ∧ Disjoint I ∅ then (1 : ℝ) else 0) =
      I.card * D - ∑ z ∈ U, ((I ∩ nb G z).card : ℝ) := by
    have a : ∑ i ∈ I, ((U.filter fun z => i ∈ nb G z).card : ℝ) = ∑ z ∈ U, ((I ∩ nb G z).card : ℝ) := by
      have : ∀ z, I ∩ nb G z = I.filter (fun i => i ∈ nb G z) := fun z => by
        ext a; simp [mem_inter, mem_filter]
      simp only [this, card_filter]
      push_cast
      exact sum_comm
    rw [← a, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← sum_subset (subset_univ I)]
    · refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (hIU hi), ite_eq_left ⟨hIU, singleton_subset_iff.2 hi, disjoint_empty_right _⟩,
        mul_one]
    · intro i _ hi
      rw [ite_eq_right (c := I ⊆ U ∧ _) fun h => hi (singleton_subset_iff.1 h.2.1), mul_zero]
  have s2 : ∑ t : V × V × V, (if t.1 ∈ U ∧ t.2.1 ∈ nb G t.1 ∧ t.2.2 ∈ nb G t.1 ∧ e t.2.1 < e t.2.2
        then (1 : ℝ) else 0) * (if I ⊆ U ∧ {t.2.1, t.2.2} ⊆ I ∧
          Disjoint I ((nb G t.1).filter fun a => e a < e t.2.1) then (1 : ℝ) else 0) =
      ∑ z ∈ U, (((I ∩ nb G z).card - 1 : ℕ) : ℝ) := by
    rw [Fintype.sum_prod_type, ← sum_subset (subset_univ U)]
    · refine sum_congr rfl fun z hz => ?_
      rw [Fintype.sum_prod_type, ← first_count e he (I ∩ nb G z)]
      refine Eq.trans ?_ (pair_ind (N := nb G z) (I := I) rfl (fun _ _ => (1 : ℝ))
        (fun i j => e i < e j ∧ ∀ a ∈ I ∩ nb G z, ¬ e a < e i))
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [ite_zero_mul_ite_zero, mul_one]
      by_cases h : i ∈ nb G z ∧ j ∈ nb G z ∧ i ∈ I ∧ j ∈ I ∧
          (e i < e j ∧ ∀ a ∈ I ∩ nb G z, ¬ e a < e i)
      · rw [ite_eq_left h, ite_eq_left]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
        refine ⟨⟨hz, h1, h2, h5⟩, hIU, insert_subset h3 (singleton_subset_iff.2 h4), ?_⟩
        rw [disjoint_left]
        intro a ha ha'
        obtain ⟨h7, h8⟩ := mem_filter.1 ha'
        exact h6 a (mem_inter.2 ⟨ha, h7⟩) h8
      · rw [ite_eq_right h, ite_eq_right]
        rintro ⟨⟨_, h1, h2, h5⟩, _, h3, h4⟩
        refine h ⟨h1, h2, h3 (by simp), h3 (by simp), h5, fun a ha h8 => ?_⟩
        obtain ⟨h7, h9⟩ := mem_inter.1 ha
        exact disjoint_left.1 h4 h7 (mem_filter.2 ⟨h9, h8⟩)
    · intro z _ hz
      exact sum_eq_zero fun p _ => by rw [ite_eq_right fun h => hz h.1, zero_mul]
  rw [s1, s2]
  have s3 : ((U.filter fun z => Disjoint I (nb G z)).card : ℝ) =
      ∑ z ∈ U, (1 - ((I ∩ nb G z).card : ℝ) + ((I ∩ nb G z).card - 1 : ℕ)) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun z _ => ?_
    split_ifs with h
    · rw [disjoint_iff_inter_eq_empty.1 h]; simp
    · have : 1 ≤ (I ∩ nb G z).card := card_pos.2 (by
        rw [← ne_empty_iff_nonempty]; exact fun h' => h (disjoint_iff_inter_eq_empty.2 h'))
      rw [Nat.cast_sub this]; push_cast; ring
  rw [s3, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **Independent sets lie in the cone.** -/
theorem ind_cn {D : ℕ} (hD0 : 0 < D) (hD : ∀ v, cd G v ≤ D) (m : ℕ) :
    ∀ U : Finset V, Cn m ((U.card : ℝ) / D) (mk G D U ∅ ∅) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
  induction m with
  | zero => exact fun U => div_nonneg (Nat.cast_nonneg _) (by positivity)
  | succ m ih =>
    intro U
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
    have key : dl ((U.card : ℝ) / D) (mk G D U ∅ ∅) = fun k => 1 / (D : ℝ) *
        ((∑ i, (if i ∈ U then ((D : ℝ) - (U.filter fun z => i ∈ nb G z).card) else 0) *
          mk G D U {i} ∅ k) + ∑ t : V × V × V, (if t.1 ∈ U ∧ t.2.1 ∈ nb G t.1 ∧ t.2.2 ∈ nb G t.1 ∧
          e t.2.1 < e t.2.2 then (1 : ℝ) else 0) *
          mk G D U {t.2.1, t.2.2} ((nb G t.1).filter fun a => e a < e t.2.1) k) := by
      funext k
      rw [sum_mk D U _ (fun i => {i}) (fun _ => ∅), sum_mk D U _ (fun t : V × V × V => {t.2.1, t.2.2})
        (fun t => (nb G t.1).filter fun a => e a < e t.2.1), ← add_div, ← sum_add_distrib]
      have c1 : ∀ j, mkF G U ∅ ∅ j = (ind G j).filter (· ⊆ U) := fun j =>
        filter_congr fun I _ => by simp
      have ext1 : ((k : ℝ) + 1) * (mkF G U ∅ ∅ (k + 1)).card =
          ∑ I ∈ mkF G U ∅ ∅ k, ((U.filter fun z => Disjoint I (nb G z)).card : ℝ) := by
        have := Nine.extend_sum (G := G) k (fun I y => if I ⊆ U ∧ y ∈ U then (1 : ℝ) else 0)
        rw [c1, c1, sum_filter]
        have l : ∑ I ∈ ind G k, (if I ⊆ U then
            ((U.filter fun z => Disjoint I (nb G z)).card : ℝ) else 0) =
            ∑ I ∈ ind G k, ∑ y ∈ FreeVolume.avail G I, if I ⊆ U ∧ y ∈ U then (1 : ℝ) else 0 := by
          refine sum_congr rfl fun I _ => ?_
          split_ifs with h
          · simp only [h, true_and]
            rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
            congr 2
            ext z; simp [FreeVolume.avail, and_comm]
          · simp [h]
        rw [l, this, card_filter]
        push_cast
        rw [mul_sum]
        refine sum_congr rfl fun K hK => ?_
        by_cases h : K ⊆ U
        · rw [ite_eq_left h, sum_congr rfl fun y hy =>
            ite_eq_left ⟨(erase_subset y K).trans h, h hy⟩, sum_const, (mem_ind.1 hK).2]
          simp
        · rw [ite_eq_right h, mul_zero]
          symm
          refine sum_eq_zero fun y hy => ite_eq_right fun h' => h fun a ha => ?_
          by_cases hay : a = y
          · rw [hay]; exact h'.2
          · exact h'.1 (mem_erase.2 ⟨hay, ha⟩)
      have rest : ∑ I ∈ ind G k, ((∑ i, (if i ∈ U then
          ((D : ℝ) - (U.filter fun z => i ∈ nb G z).card) else 0) *
          if I ⊆ U ∧ {i} ⊆ I ∧ Disjoint I ∅ then (1 : ℝ) else 0) +
          ∑ t : V × V × V, (if t.1 ∈ U ∧ t.2.1 ∈ nb G t.1 ∧ t.2.2 ∈ nb G t.1 ∧ e t.2.1 < e t.2.2
          then (1 : ℝ) else 0) * if I ⊆ U ∧ {t.2.1, t.2.2} ⊆ I ∧
          Disjoint I ((nb G t.1).filter fun a => e a < e t.2.1) then (1 : ℝ) else 0) =
          ∑ I ∈ mkF G U ∅ ∅ k, (((U.filter fun z => Disjoint I (nb G z)).card : ℝ) - U.card + k * D) := by
        rw [c1, sum_filter]
        refine sum_congr rfl fun I hI => ?_
        split_ifs with h
        · rw [← (mem_ind.1 hI).2, deficit e he D h]
        · simp [h]
      rw [rest, sum_add_distrib, sum_sub_distrib, ← ext1, sum_const, sum_const]
      simp only [dl, mk, nsmul_eq_mul]
      field_simp
      ring
    rw [key]
    refine Cn.smul (by positivity) (Cn.add (Cn.sum _ _ fun i _ => ?_) (Cn.sum _ _ fun t _ => ?_))
    · refine Cn.smul ?_ ((mk_cn hD0 hD ih U {i} ∅).lower ?_)
      · split_ifs
        · have : (U.filter fun z => i ∈ nb G z).card ≤ D :=
            (card_le_card fun z hz => mem_nb_comm.1 (mem_filter.1 hz).2).trans (hD i)
          have : ((U.filter fun z => i ∈ nb G z).card : ℝ) ≤ D := by exact_mod_cast this
          linarith
        · exact le_rfl
      · simp
    · refine Cn.smul (by split_ifs <;> norm_num) ((mk_cn hD0 hD ih U _ _).lower ?_)
      have : ((nb G t.1).filter fun a => e a < e t.2.1).card ≤ D :=
        (card_filter_le _ _).trans (hD t.1)
      have : (((nb G t.1).filter fun a => e a < e t.2.1).card : ℝ) ≤ D := by exact_mod_cast this
      rw [sub_div]
      have := (div_le_one hD').2 this
      linarith

end FixedSize.Cone
