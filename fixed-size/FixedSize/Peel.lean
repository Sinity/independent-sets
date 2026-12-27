import FixedSize.Core

/-!
# Splitting off the complete components
-/

open Finset DaviesKangOccupancy Polynomial
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- `v` lies on an induced path with three vertices. -/
def OnPath {W : Type u} (G : SimpleGraph W) (v : W) : Prop := ∃ x u y, x ≠ y ∧ G.Adj u x ∧
  G.Adj u y ∧ ¬ G.Adj x y ∧ (v = x ∨ v = u ∨ v = y)

variable {G}

/-- The closed neighbourhood of a vertex on no induced path is a complete component. -/
theorem nb_const {v : V} (hv : ¬ OnPath G v) {u : V} (hu : u ∈ nb G v) : nb G u = nb G v := by
  have key : ∀ a b, G.Adj v a → G.Adj v b → a ≠ b → G.Adj a b := by
    intro a b ha hb hab
    by_contra h
    exact hv ⟨a, v, b, hab, ha, hb, h, Or.inr (Or.inl rfl)⟩
  rcases mem_nb.1 hu with rfl | hu
  · rfl
  ext w
  rw [mem_nb, mem_nb]
  constructor
  · rintro (rfl | hw)
    · exact Or.inr hu
    · by_contra h
      push Not at h
      exact hv ⟨v, u, w, h.1.symm, hu.symm, hw, h.2, Or.inl rfl⟩
  · rintro (rfl | hw)
    · exact Or.inr hu.symm
    · by_cases h : w = u
      · exact Or.inl h
      · exact Or.inr (key u w hu hw (Ne.symm h))

theorem nb_adj {v : V} (hv : ¬ OnPath G v) {a b : V} (ha : a ∈ nb G v) (hab : G.Adj a b) :
    b ∈ nb G v := by
  rw [← nb_const hv ha]; exact mem_nb.2 (Or.inr hab)

theorem nb_clique {v : V} (hv : ¬ OnPath G v) {a b : V} (ha : a ∈ nb G v) (hb : b ∈ nb G v)
    (hab : a ≠ b) : G.Adj a b := by
  rw [← nb_const hv ha] at hb
  rcases mem_nb.1 hb with rfl | h
  · exact absurd rfl hab
  · exact h

/-- The part of the graph outside the component of `v`. -/
abbrev Out (G : SimpleGraph V) (v : V) : Type u := {w : V // w ∉ nb G v}

def outG (G : SimpleGraph V) (v : V) : SimpleGraph (Out G v) := G.comap Subtype.val

section step

variable {v : V} (hv : ¬ OnPath G v)
include hv

theorem out_nb (w : Out G v) : (nb (outG G v) w).map (Function.Embedding.subtype _) = nb G w.1 := by
  ext a
  simp only [mem_map, mem_nb, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨b, rfl | h, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr h
  · intro h
    have ha : a ∉ nb G v := by
      rcases h with rfl | h
      · exact w.2
      · exact fun ha => w.2 (nb_adj hv ha h.symm)
    refine ⟨⟨a, ha⟩, ?_, rfl⟩
    rcases h with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr h

theorem out_cd (w : Out G v) : cd (outG G v) w = cd G w.1 := by
  rw [cd, cd, ← out_nb hv, card_map]

theorem out_onPath (w : Out G v) : OnPath (outG G v) w ↔ OnPath G w.1 := by
  constructor
  · rintro ⟨x, u, y, h1, h2, h3, h4, h5⟩
    refine ⟨x.1, u.1, y.1, fun e => h1 (Subtype.ext e), h2, h3, h4, ?_⟩
    rcases h5 with rfl | rfl | rfl <;> simp
  · rintro ⟨x, u, y, h1, h2, h3, h4, h5⟩
    have hu : u ∉ nb G v := by
      intro hu
      have hx := nb_adj hv hu h2
      have hy := nb_adj hv hu h3
      rcases h5 with h | h | h
      · exact w.2 (h ▸ hx)
      · exact w.2 (h ▸ hu)
      · exact w.2 (h ▸ hy)
    have hx : x ∉ nb G v := fun h => hu (nb_adj hv h h2.symm)
    have hy : y ∉ nb G v := fun h => hu (nb_adj hv h h3.symm)
    refine ⟨⟨x, hx⟩, ⟨u, hu⟩, ⟨y, hy⟩, fun e => h1 (congrArg Subtype.val e), h2, h3, h4, ?_⟩
    rcases h5 with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))

theorem not_onPath_of_mem {a : V} (ha : a ∈ nb G v) : ¬ OnPath G a := by
  rintro ⟨x, u, y, h1, h2, h3, h4, h5⟩
  have hu : u ∈ nb G v := by
    rcases h5 with rfl | rfl | rfl
    · exact nb_adj hv ha h2.symm
    · exact ha
    · exact nb_adj hv ha h3.symm
  exact h4 (nb_clique hv (nb_adj hv hu h2) (nb_adj hv hu h3) h1)

/-- Counting a property of vertices inside and outside the component. -/
theorem card_split (P : V → Prop) [DecidablePred P] : (univ.filter P).card =
    (univ.filter fun w : Out G v => P w.1).card + ((nb G v).filter P).card := by
  have e : ((univ.filter fun w : Out G v => P w.1).map (Function.Embedding.subtype _)) =
      (univ.filter P).filter (fun w => w ∉ nb G v) := by
    ext a
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨b, h, rfl⟩; exact ⟨h, b.2⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨a, h'⟩, h, rfl⟩
  rw [← card_map (Function.Embedding.subtype _), e, ← card_filter_add_card_filter_not
    (s := univ.filter P) (fun w => w ∉ nb G v)]
  congr 2
  ext a
  simp only [mem_filter, mem_univ, true_and, not_not]
  tauto

omit hv in
/-- Independent sets avoiding the component. -/
theorem card_avoid (k : ℕ) :
    ((ind G k).filter fun I => Disjoint I (nb G v)).card = indCount (outG G v) k := by
  rw [indCount]
  symm
  refine card_bij (fun J _ => J.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro J hJ
    obtain ⟨h1, h2⟩ := mem_ind.1 hJ
    refine mem_filter.2 ⟨mem_ind.2 ⟨?_, by rw [card_map, h2]⟩, ?_⟩
    · intro a ha b hb
      obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
      exact h1 a ha' b hb'
    · rw [disjoint_left]
      intro a ha
      obtain ⟨a, _, rfl⟩ := mem_map.1 ha
      exact a.2
  · intro J _ J' _ h
    exact map_injective _ h
  · intro I hI
    obtain ⟨h1, h2⟩ := mem_filter.1 hI
    obtain ⟨h3, h4⟩ := mem_ind.1 h1
    have hs : ∀ a ∈ I, a ∉ nb G v := fun a ha => disjoint_left.1 h2 ha
    have e : (I.subtype fun w => w ∉ nb G v).map (Function.Embedding.subtype _) = I :=
      subtype_map_of_mem hs
    refine ⟨I.subtype fun w => w ∉ nb G v, mem_ind.2 ⟨?_, ?_⟩, e⟩
    · intro a ha b hb
      exact h3 a.1 (mem_subtype.1 ha) b.1 (mem_subtype.1 hb)
    · rw [← h4, ← congrArg card e, card_map]

theorem indCount_step (k : ℕ) : indCount G (k + 1) =
    indCount (outG G v) (k + 1) + cd G v * indCount (outG G v) k := by
  rw [← card_avoid, ← card_avoid, indCount,
    ← card_filter_add_card_filter_not (s := ind G (k + 1)) (fun I => Disjoint I (nb G v)), cd,
    ← card_product]
  congr 1
  symm
  refine card_bij (fun q _ => insert q.1 q.2) ?_ ?_ ?_
  · rintro ⟨q, J⟩ h
    obtain ⟨hq, hJ⟩ := mem_product.1 h
    obtain ⟨hJ, hd⟩ := mem_filter.1 hJ
    obtain ⟨h1, h2⟩ := mem_ind.1 hJ
    simp only at hq hd h1 h2 ⊢
    have hn : ∀ a ∈ J, ¬ G.Adj q a := fun a ha e => disjoint_left.1 hd ha (nb_adj hv hq e)
    refine mem_filter.2 ⟨mem_ind.2 ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb
      rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
      · rw [ha', hb']; exact G.irrefl
      · rw [ha']; exact hn b hb'
      · rw [hb']; exact fun e => hn a ha' e.symm
      · exact h1 a ha' b hb'
    · rw [card_insert_of_notMem (fun e => disjoint_left.1 hd e hq), h2]
    · exact fun e => disjoint_left.1 e (mem_insert_self _ _) hq
  · rintro ⟨q, J⟩ h ⟨q', J'⟩ h' e
    obtain ⟨hq, hJ⟩ := mem_product.1 h
    obtain ⟨hq', hJ'⟩ := mem_product.1 h'
    have hd := (mem_filter.1 hJ).2
    have hd' := (mem_filter.1 hJ').2
    simp only at hq hq' hd hd' e
    have h1 : q = q' := by
      have : q ∈ insert q' J' := e ▸ mem_insert_self q J
      rcases mem_insert.1 this with h | h
      · exact h
      · exact absurd hq (disjoint_left.1 hd' h)
    subst h1
    have : J = J' := by
      rw [← erase_insert (fun h => disjoint_left.1 hd h hq), e,
        erase_insert (fun h => disjoint_left.1 hd' h hq)]
    rw [this]
  · intro I hI
    obtain ⟨hI, hd⟩ := mem_filter.1 hI
    obtain ⟨h1, h2⟩ := mem_ind.1 hI
    obtain ⟨q, hq, hqv⟩ := not_disjoint_iff.1 hd
    refine ⟨(q, I.erase q), mem_product.2 ⟨hqv, mem_filter.2 ⟨mem_ind.2 ⟨?_, ?_⟩, ?_⟩⟩,
      insert_erase hq⟩
    · exact fun a ha b hb => h1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    · rw [card_erase_of_mem hq, h2]; rfl
    · rw [disjoint_left]
      intro a ha hav
      obtain ⟨h3, h4⟩ := mem_erase.1 ha
      exact h1 a h4 q hq (nb_clique hv hav hqv h3)

theorem genA_step : genA G = lin (cd G v) * genA (outG G v) := by
  ext k
  rcases k with _ | k
  · rw [lin_coeff_zero, genA_coeff, genA_coeff, indCount_zero, indCount_zero]
  · rw [lin_coeff_succ, genA_coeff, genA_coeff, genA_coeff, indCount_step hv]
    push_cast; ring

end step

/-- **Splitting off all complete components.** `H` is the rest and `L` lists the orders. -/
theorem peel (n : ℕ) : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (L : Multiset ℕ), NoComplete H ∧
      (∀ i ∈ L, 0 < i ∧ ∃ v, cd G v = i) ∧ (∀ w, ∃ v, OnPath G v ∧ cd G v = cd H w) ∧
      Fintype.card V = Fintype.card W + L.sum ∧
      Fintype.card W = (univ.filter (OnPath G)).card ∧
      (∀ i, (univ.filter fun v => cd G v = i).card =
        (univ.filter fun w => cd H w = i).card + i * L.count i) ∧
      genA G = (L.map fun i : ℕ => lin (i : ℝ)).prod * genA H := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ G hn
  by_cases hc : ∀ v, OnPath G v
  · exact ⟨V, inferInstance, G, 0, hc, by simp, fun w => ⟨w, hc w, rfl⟩, by simp,
      by rw [filter_true_of_mem fun v _ => hc v, card_univ], by simp, by simp⟩
  push Not at hc
  obtain ⟨v, hv⟩ := hc
  have sp := card_split (G := G) hv (fun _ => True)
  simp only [filter_true, card_univ] at sp
  have cp : (nb G v).card = cd G v := rfl
  have hpos := cd_pos (G := G) v
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7⟩ :=
    ih (Fintype.card (Out G v)) (by omega) (Out G v) (outG G v) rfl
  refine ⟨W, iW, H, cd G v ::ₘ L, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases Multiset.mem_cons.1 hi with rfl | hi
    · exact ⟨hpos, v, rfl⟩
    · obtain ⟨a, w, hw⟩ := h2 i hi
      exact ⟨a, w.1, by rw [← out_cd hv, hw]⟩
  · intro w
    obtain ⟨a, ha', ha⟩ := h3 w
    exact ⟨a.1, (out_onPath hv a).1 ha', by rw [← out_cd hv, ha]⟩
  · rw [Multiset.sum_cons]; omega
  · rw [h5, card_split hv (OnPath G), filter_false_of_mem fun a ha => not_onPath_of_mem hv ha,
      card_empty, add_zero]
    congr 1
    ext w; simp [out_onPath hv]
  · intro i
    rw [card_split hv (fun a => cd G a = i)]
    have e1 : (univ.filter fun w : Out G v => cd G w.1 = i) =
        univ.filter fun w => cd (outG G v) w = i := by ext w; simp [out_cd hv]
    have e2 : ((nb G v).filter fun a => cd G a = i).card = if cd G v = i then i else 0 := by
      have : ∀ a ∈ nb G v, cd G a = cd G v := fun a ha => by rw [cd, cd, nb_const hv ha]
      split_ifs with h
      · rw [filter_true_of_mem fun a ha => (this a ha).trans h, cp, h]
      · rw [filter_false_of_mem fun a ha e => h ((this a ha).symm.trans e), card_empty]
    rw [e1, h6, e2, Multiset.count_cons]
    by_cases h : i = cd G v
    · rw [ite_eq_left h.symm, ite_eq_left h]; ring
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; ring
  · rw [genA_step hv, h7, Multiset.map_cons, Multiset.prod_cons, mul_assoc]

/-- `v` lies on an induced path with three vertices if and only if its component is not complete. -/
theorem onPath_iff (v : V) :
    OnPath G v ↔ ¬ G.IsClique (G.connectedComponentMk v).supp := by
  constructor
  · rintro ⟨x, u, y, h1, h2, h3, h4, h5⟩ hc
    have ru : G.Reachable u v := by
      rcases h5 with rfl | rfl | rfl
      · exact h2.reachable
      · exact SimpleGraph.Reachable.refl _
      · exact h3.reachable
    have mx : x ∈ (G.connectedComponentMk v).supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact h2.symm.reachable.trans ru
    have my : y ∈ (G.connectedComponentMk v).supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact h3.symm.reachable.trans ru
    exact h4 (hc mx my h1)
  · intro hc
    by_contra hv
    apply hc
    have walk : ∀ a b, G.Walk a b → a ∈ nb G v → b ∈ nb G v := by
      intro a b w
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (nb_adj hv ha h)
    have mem : ∀ a ∈ (G.connectedComponentMk v).supp, a ∈ nb G v := by
      intro a ha
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at ha
      obtain ⟨w⟩ := ha.symm
      exact walk v a w (self_mem_nb G v)
    exact fun a ha b hb hab => nb_clique hv (mem a ha) (mem b hb) hab

end FixedSize
