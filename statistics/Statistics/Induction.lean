/-
Adapted from the Davies-Kang occupancy proofs by Cinna Davis and OpenAI Codex
(1337isnot1337/solved-conjectures at 7321bdbfad2d8114b73205d94ea99c337c31c0aa, MIT license,
see LICENSE.upstream in the repository root) and from this repository's variance proof.
-/
import Statistics.Test
import Statistics.Moves

/-!
# Induction on the number of vertices

The bound at positive activities, and the fact that equality forces a union of cliques.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V] {ι : Type} [Fintype ι]
namespace Stat

theorem main (n : ℕ) : ∀ {V : Type u} [Fintype V], Fintype.card V = n →
    ∀ (G : SimpleGraph V) (x : V → ℝ) (f : Finset V → ι → ℝ) (e : V → ι → ℝ),
      (∀ v, 0 < x v) → (∀ v, ∑ c, (e v c)^2 ≤ 1) → Inc f e G →
      0 ≤ vgf f G x ∧ (vgf f G x = 0 → Cluster G) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ hcard G₀ x₀ f e hx₀ he hf₀
  have zero : ∀ (G : SimpleGraph V) (y : V → ℝ), Inc f e G → (∀ v, 0 ≤ y v) →
      (∃ v, y v = 0) → 0 ≤ vgf f G y := by
    intro G y hG hy ⟨v₀, hv₀⟩
    let g := Function.Embedding.subtype (fun v : V => 0 < y v)
    have hoff : ∀ v, v ∉ Set.range g → y v = 0 := by
      intro v hv
      have : ¬ 0 < y v := fun h => hv ⟨⟨v, h⟩, rfl⟩
      exact le_antisymm (not_lt.1 this) (hy v)
    rw [vgf_transport G g y hoff f]
    have hlt : Fintype.card {v : V // 0 < y v} < n := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (p := fun v => 0 < y v) (x := v₀) (by simp [hv₀])
    exact (ih _ hlt rfl (G.comap g) (y ∘ g) _ (fun w => e (g w)) (fun w => w.2)
      (fun w => he _) (inc_comap g hG)).1
  have nn : ∀ (G : SimpleGraph V) (y : V → ℝ), Inc f e G → (∀ v, 0 < y v) →
      0 ≤ vgf f G y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨G₁, y₁, hG₁, hy₁, hneg⟩ := hcon
    set T := ∑ v, y₁ v
    have hyK : y₁ ∈ Kset (V := V) 0 T :=
      ⟨fun v => (hy₁ v).le, sum_nonneg fun v _ => (hy₁ v).le, le_rfl⟩
    have hmG : ∀ G : SimpleGraph V, ∃ m ∈ Kset (V := V) 0 T,
        IsMinOn (vgf f G) (Kset 0 T) m := fun G =>
      (isCompact_Kset 0 T).exists_isMinOn ⟨y₁, hyK⟩ (continuous_gap f G T)
    choose m hmK hmmin using hmG
    obtain ⟨Gs, hGsm, hGs⟩ := Finset.exists_min_image
      (univ.filter fun G : SimpleGraph V => Inc f e G) (fun G => vgf f G (m G))
      ⟨G₁, by simp [hG₁]⟩
    have hInc : Inc f e Gs := (mem_filter.1 hGsm).2
    set xs := m Gs
    set c := vgf f Gs xs with hc
    have hmin : ∀ G, Inc f e G → ∀ y ∈ Kset (V := V) 0 T, c ≤ vgf f G y :=
      fun G hG y hy => (hGs G (by simp [hG])).trans (hmmin G hy)
    have hc0 : c < 0 := (hmin G₁ hG₁ y₁ hyK).trans_lt hneg
    have hxs : ∀ v, 0 < xs v := by
      intro v
      rcases ((hmK Gs).1 v).eq_or_lt with h | h
      · exact absurd (zero Gs xs hInc (hmK Gs).1 ⟨v, h.symm⟩) (not_le.2 hc0)
      · exact h
    have good : ∀ G, Inc f e G → ∀ y : V → ℝ, (∀ v, 0 < y v) → ∑ v, y v ≤ T →
        c ≤ vgf f G y := fun G hG y hy hT =>
      hmin G hG y ⟨fun v => (hy v).le, sum_nonneg fun v _ => (hy v).le, hT⟩
    have half : ∀ i j, Gs.Adj i j → nb Gs i = nb Gs j → xs j ≤ xs i → False := by
      intro i j hij hnb hle
      have hne := Gs.ne_of_adj hij
      have h1 := twin_slide f xs hij hnb (xs j)
      have h2 : 0 ≤ vgf f Gs (vshift xs (vdir i j j 1 0) (xs j)) := by
        refine zero Gs _ hInc (fun v => ?_) ⟨j, slide_zero xs hne⟩
        by_cases h : v = j
        · rw [h, slide_zero xs hne]
        · exact (slide_other xs hxs v h).le
      have h3 : c ≤ vgf f Gs (vshift xs (vdir i j j 1 0) (-xs j)) := by
        refine hmin Gs hInc _ ⟨slide_back xs hne hxs hle, ?_, ?_⟩
        · exact sum_nonneg fun v _ => slide_back xs hne hxs hle v
        · rw [slide_sum]; exact (hmK Gs).2.2
      linarith only [h1, h2, h3, hc0, hc]
    have htw : ∀ i j, Gs.Adj i j → nb Gs i ≠ nb Gs j := by
      intro i j hij hnb
      rcases le_total (xs j) (xs i) with h | h
      · exact half i j hij hnb h
      · exact half j i hij.symm hnb.symm h
    obtain ⟨hE, hB⟩ := ordered hxs (hmK Gs).2.2 (good Gs hInc)
      (fun i j k _ _ hik _ => good _ (inc_addEdge hik hInc) xs hxs (hmK Gs).2.2) rfl htw
    exact absurd (ordered_gap hxs he hInc hE hB).1 (not_le.2 hc0)
  refine ⟨nn G₀ x₀ hf₀ hx₀, fun h0 => ?_⟩
  by_contra hnc
  have half : ∀ i j, G₀.Adj i j → nb G₀ i = nb G₀ j → x₀ j ≤ x₀ i → False := by
    intro i j hij hnb hle
    have hne := G₀.ne_of_adj hij
    set y := vshift x₀ (vdir i j j 1 0) (x₀ j) with hy
    have hyj : y j = 0 := slide_zero x₀ hne
    have hyo : ∀ v, v ≠ j → 0 < y v := fun v hv => slide_other x₀ hx₀ v hv
    have h1 := twin_slide f x₀ hij hnb (x₀ j)
    have h2 : 0 ≤ vgf f G₀ y := by
      refine zero G₀ y hf₀ (fun v => ?_) ⟨j, hyj⟩
      by_cases h : v = j
      · rw [h, hyj]
      · exact (hyo v h).le
    have h3 : 0 ≤ vgf f G₀ (vshift x₀ (vdir i j j 1 0) (-x₀ j)) := by
      by_cases hz : ∃ v, vshift x₀ (vdir i j j 1 0) (-x₀ j) v = 0
      · exact zero G₀ _ hf₀ (slide_back x₀ hne hx₀ hle) hz
      · push Not at hz
        exact nn G₀ _ hf₀ (fun v => lt_of_le_of_ne (slide_back x₀ hne hx₀ hle v) (hz v).symm)
    have h4 : vgf f G₀ y = 0 := by linarith only [h0, h1, h2, h3]
    let g := Function.Embedding.subtype (fun v : V => v ≠ j)
    have hoff : ∀ v, v ∉ Set.range g → y v = 0 := by
      intro v hv
      have : v = j := by
        by_contra h; exact hv ⟨⟨v, h⟩, rfl⟩
      rw [this, hyj]
    rw [vgf_transport G₀ g y hoff f] at h4
    have hlt : Fintype.card {v : V // v ≠ j} < n := by
      rw [← hcard]
      exact Fintype.card_subtype_lt (p := fun v => v ≠ j) (x := j) (by simp)
    exact hnc (cluster_of_twin hij hnb
      ((ih _ hlt rfl (G₀.comap g) (y ∘ g) _ (fun w => e (g w)) (fun w => hyo w w.2)
        (fun w => he _) (inc_comap g hf₀)).2 h4))
  have htw : ∀ i j, G₀.Adj i j → nb G₀ i ≠ nb G₀ j := by
    intro i j hij hnb
    rcases le_total (x₀ j) (x₀ i) with h | h
    · exact half i j hij hnb h
    · exact half j i hij.symm hnb.symm h
  obtain ⟨hE, hB⟩ := ordered (T := ∑ v, x₀ v) hx₀ le_rfl (fun y hy _ => nn G₀ y hf₀ hy)
    (fun i j k _ _ hik _ => nn _ x₀ (inc_addEdge hik hf₀) hx₀) h0 htw
  exact ((ordered_gap hx₀ he hf₀ hE hB).2 hnc).ne' h0

end Stat
end DaviesKangOccupancy
