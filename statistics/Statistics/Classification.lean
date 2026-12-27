import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Graphs of maximum degree two

A graph in which no vertex has three neighbors and no proper nonempty set of vertices is closed
under adjacency is a path or a cycle.
-/

open Finset
open scoped Classical
namespace DaviesKangOccupancy
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- `f 0, …, f m` is a path in `G`. -/
def IsP (G : SimpleGraph V) (m : ℕ) (f : ℕ → V) : Prop :=
  (∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) ∧ ∀ i < m, G.Adj (f i) (f (i + 1))

theorem IsP.lt_card {m : ℕ} {f : ℕ → V} (h : IsP G m f) : m < Fintype.card V := by
  have := Fintype.card_le_of_injective (fun i : Fin (m + 1) => f i) (fun i j hij =>
    Fin.ext (h.1 i (by omega) j (by omega) hij))
  rw [Fintype.card_fin] at this
  omega

theorem exists_spanning_path [Nonempty V]
    (hdeg : ∀ c a b d, G.Adj c a → G.Adj c b → G.Adj c d → a ≠ b → a ≠ d → b ≠ d → False)
    (hcl : ∀ A : Finset V, A.Nonempty → (∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A) → A = univ) :
    ∃ m f, IsP G m f ∧ (∀ v, ∃ i ≤ m, f i = v) ∧
      ∀ i j, i < j → j ≤ m → G.Adj (f i) (f j) → j = i + 1 ∨ i = 0 ∧ j = m := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let P : ℕ → Prop := fun m => ∃ f, IsP G m f
  have hP0 : P 0 := ⟨fun _ => v₀, fun i hi j hj _ => by omega, fun i hi => by omega⟩
  set m := Nat.findGreatest P (Fintype.card V) with hm
  obtain ⟨f, hf⟩ : P m := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  have hmax : ¬ P (m + 1) := by
    rintro ⟨g, hg⟩
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self m) hg.lt_card.le ⟨g, hg⟩
  have inner : ∀ i, 0 < i → i < m → ∀ v, G.Adj (f i) v → v = f (i - 1) ∨ v = f (i + 1) := by
    intro i h0 h1 v hv
    by_contra hc
    push Not at hc
    have a1 := (hf.2 (i - 1) (by omega)).symm
    rw [Nat.sub_add_cancel h0] at a1
    refine hdeg (f i) (f (i - 1)) (f (i + 1)) v a1 (hf.2 i h1) hv (fun h => ?_) (Ne.symm hc.1)
      (Ne.symm hc.2)
    have := hf.1 _ (by omega) _ (by omega) h
    omega
  let A : Finset V := (range (m + 1)).image f
  have memA : ∀ v, v ∈ A ↔ ∃ i ≤ m, f i = v := by
    intro v
    simp only [A, mem_image, mem_range]
    exact ⟨fun ⟨i, h, e⟩ => ⟨i, by omega, e⟩, fun ⟨i, h, e⟩ => ⟨i, by omega, e⟩⟩
  have hA : A = univ := by
    refine hcl A ⟨f 0, (memA _).2 ⟨0, Nat.zero_le _, rfl⟩⟩ ?_
    intro u hu v huv
    obtain ⟨i, hi, rfl⟩ := (memA u).1 hu
    by_contra hv
    have hv' : ∀ j ≤ m, f j ≠ v := fun j hj h => hv ((memA v).2 ⟨j, hj, h⟩)
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      -- extend at the beginning
      apply hmax
      refine ⟨fun j => if j = 0 then v else f (j - 1), ?_, ?_⟩
      · intro a ha b hb hab
        by_cases h1 : a = 0 <;> by_cases h2 : b = 0
        · omega
        · simp only [h1, h2, ite_true, ite_false] at hab
          exact (hv' (b - 1) (by omega) hab.symm).elim
        · simp only [h1, h2, ite_true, ite_false] at hab
          exact (hv' (a - 1) (by omega) hab).elim
        · simp only [h1, h2, ite_false] at hab
          have := hf.1 _ (by omega) _ (by omega) hab
          omega
      · intro a ha
        by_cases h1 : a = 0
        · subst h1; simpa using huv.symm
        · have := hf.2 (a - 1) (by omega)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)] at this
          simpa [h1] using this
    · rcases hi.eq_or_lt with h1 | h1
      · subst h1
        -- extend at the end
        apply hmax
        refine ⟨fun j => if j = m + 1 then v else f j, ?_, ?_⟩
        · intro a ha b hb hab
          by_cases h1 : a = m + 1 <;> by_cases h2 : b = m + 1
          · omega
          · simp only [h1, h2, ite_true, ite_false] at hab
            exact (hv' b (by omega) hab.symm).elim
          · simp only [h1, h2, ite_true, ite_false] at hab
            exact (hv' a (by omega) hab).elim
          · simp only [h1, h2, ite_false] at hab
            exact hf.1 _ (by omega) _ (by omega) hab
        · intro a ha
          by_cases h1 : a = m
          · subst h1; simpa using huv
          · have h2 : a ≠ m + 1 := by omega
            have := hf.2 a (by omega)
            simpa [h1, h2] using this
      · rcases inner i h0 h1 v huv with h | h
        · exact hv' (i - 1) (by omega) h.symm
        · exact hv' (i + 1) (by omega) h.symm
  refine ⟨m, f, hf, fun v => (memA v).1 (by rw [hA]; exact mem_univ v), ?_⟩
  intro i j hij hj hadj
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · rcases hj.eq_or_lt with h1 | h1
    · exact Or.inr ⟨h0, h1⟩
    · left
      rcases inner j (by omega) h1 _ hadj.symm with h | h
      · have := hf.1 _ (by omega) _ (by omega) h; omega
      · have := hf.1 _ (by omega) _ (by omega) h; omega
  · left
    rcases inner i h0 (by omega) _ hadj with h | h
    · have := hf.1 _ (by omega) _ (by omega) h; omega
    · exact hf.1 _ (by omega) _ (by omega) h

end DaviesKangOccupancy
