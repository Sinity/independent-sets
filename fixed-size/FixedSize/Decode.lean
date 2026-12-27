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
# Decoding an exchange

In an output `J` of an exchange along a circuit we see neither the removed vertices nor the circuit.
A configuration `(U, C)` records them. Revealing the sets `U ∩ N z` label by label shows that the
products of the weights over all configurations through a given vertex add up to at most one.
-/

open Finset
open scoped Classical

noncomputable section

namespace FixedSize

variable {α : Type*} (N : α → Finset α)

/-- `U` was removed and `C ⊆ J` inserted. The sets `U ∩ N z` come from the list `opt z`. -/
structure Config (J : Finset α) (opt : α → Finset (Finset α)) (U C : Finset α) : Prop where
  sub : C ⊆ J
  full : ∀ a ∈ U, ∀ z ∈ J, a ∈ N z → z ∈ C
  touch : ∀ a ∈ U, ∃ z ∈ C, a ∈ N z
  conn : ∀ P ⊆ C, P.Nonempty →
    (∀ a ∈ U, (∃ z ∈ P, a ∈ N z) → ∀ z ∈ C, a ∈ N z → z ∈ P) → P = C
  mem_opt : ∀ z ∈ C, U ∩ N z ∈ opt z

theorem decode_aux (J : Finset α) (opt : α → Finset (Finset α)) (w : α → ℝ)
    (h0 : ∀ z, 0 ≤ w z)
    (h1 : ∀ z a, a ∈ N z → w z * ((opt z).filter (fun T => a ∈ T)).card ≤ 1)
    (F : Finset (Finset α × Finset α)) (hF : ∀ q ∈ F, Config N J opt q.1 q.2)
    (x : α) (A P : Finset α) (hx : x ∈ A)
    (hA : ∀ q ∈ F, A ⊆ q.1) (hP : ∀ q ∈ F, P ⊆ q.2)
    (hK : ∀ q ∈ F, ∀ z ∈ P, q.1 ∩ N z ⊆ A) :
    ∑ q ∈ F, ∏ z ∈ q.2 \ P, w z ≤ 1 := by
  induction hn : (J \ P).card using Nat.strong_induction_on generalizing F A P with
  | _ n ih =>
  by_cases hc : ∀ a ∈ A, ∀ z ∈ J, a ∈ N z → z ∈ P
  · -- everything is known
    have huniq : ∀ q ∈ F, q = (A, P) := by
      intro q hq
      have g := hF q hq
      have hPC : P = q.2 := by
        apply g.conn P (hP q hq)
        · obtain ⟨z, hz, hxz⟩ := g.touch x (hA q hq hx)
          exact ⟨z, hc x hx z (g.sub hz) hxz⟩
        · rintro a ha ⟨z, hz, haz⟩ y hy hay
          exact hc a (hK q hq z hz (mem_inter.2 ⟨ha, haz⟩)) y (g.sub hy) hay
      have hUA : q.1 = A := by
        refine Subset.antisymm (fun a ha => ?_) (hA q hq)
        obtain ⟨z, hz, haz⟩ := g.touch a ha
        exact hK q hq z (hPC ▸ hz) (mem_inter.2 ⟨ha, haz⟩)
      exact Prod.ext hUA hPC.symm
    have hsub : F ⊆ {(A, P)} := fun q hq => mem_singleton.2 (huniq q hq)
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => prod_nonneg fun z _ => h0 z)).trans ?_
    simp
  · push Not at hc
    obtain ⟨a, ha, z, hzJ, haz, hzP⟩ := hc
    have hzC : ∀ q ∈ F, z ∈ q.2 := fun q hq => (hF q hq).full a (hA q hq ha) z hzJ haz
    -- split by the value of `U ∩ N z`
    have hmaps : ∀ q ∈ F, q.1 ∩ N z ∈ (opt z).filter (fun T => a ∈ T) := fun q hq =>
      mem_filter.2 ⟨(hF q hq).mem_opt z (hzC q hq), mem_inter.2 ⟨hA q hq ha, haz⟩⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine le_trans (sum_le_sum (g := fun _ => w z) fun T _ => ?_) ?_
    · have step := ih (J \ insert z P).card
        (by
          rw [← hn]
          apply card_lt_card
          refine ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun h => ?_⟩
          exact (mem_sdiff.1 (h (mem_sdiff.2 ⟨hzJ, hzP⟩))).2 (mem_insert_self _ _))
        (F.filter (fun q => q.1 ∩ N z = T)) (fun q hq => hF q (mem_filter.1 hq).1)
        (A ∪ T) (insert z P) (mem_union_left _ hx)
        (fun q hq => by
          obtain ⟨hq', rfl⟩ := mem_filter.1 hq
          exact union_subset (hA q hq') inter_subset_left)
        (fun q hq => insert_subset (hzC q (mem_filter.1 hq).1) (hP q (mem_filter.1 hq).1))
        (fun q hq y hy => by
          obtain ⟨hq', rfl⟩ := mem_filter.1 hq
          rcases mem_insert.1 hy with rfl | hy
          · exact subset_union_right
          · exact (hK q hq' y hy).trans subset_union_left) rfl
      have e : ∀ q ∈ F.filter (fun q => q.1 ∩ N z = T),
          ∏ y ∈ q.2 \ P, w y = w z * ∏ y ∈ q.2 \ insert z P, w y := by
        intro q hq
        have hm : z ∈ q.2 \ P := mem_sdiff.2 ⟨hzC q (mem_filter.1 hq).1, hzP⟩
        rw [← mul_prod_erase _ _ hm]
        congr 2
        ext y
        simp only [mem_erase, mem_sdiff, mem_insert]
        tauto
      rw [sum_congr rfl e, ← mul_sum]
      exact mul_le_of_le_one_right (h0 z) step
    · rw [sum_const, nsmul_eq_mul, mul_comm]
      exact h1 z a haz

/-- The products of the weights over all configurations through `x` add up to at most one. -/
theorem decode (J : Finset α) (opt : α → Finset (Finset α)) (w : α → ℝ)
    (h0 : ∀ z, 0 ≤ w z)
    (h1 : ∀ z a, a ∈ N z → w z * ((opt z).filter (fun T => a ∈ T)).card ≤ 1)
    (F : Finset (Finset α × Finset α)) (x : α)
    (hF : ∀ q ∈ F, Config N J opt q.1 q.2 ∧ x ∈ q.1) :
    ∑ q ∈ F, ∏ z ∈ q.2, w z ≤ 1 := by
  have := decode_aux N J opt w h0 h1 F (fun q hq => (hF q hq).1) x {x} ∅ (mem_singleton_self x)
    (fun q hq => singleton_subset_iff.2 (hF q hq).2) (fun _ _ => empty_subset _)
    (fun _ _ z hz => absurd hz (notMem_empty z))
  simpa using this

end FixedSize
