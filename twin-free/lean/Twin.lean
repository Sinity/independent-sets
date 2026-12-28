import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cambie–Wagner Q24. The split graphs and complete joins of §2 of
Sinity, Maximal independent sets and vertex covers in twin-free graphs.
All neighbourhoods are open. -/
namespace Twin
open Set
variable {V W I J : Type}

def Free (G : SimpleGraph V) (s : Set V) := ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y
def TF (G : SimpleGraph V) := Function.Injective G.neighborSet
noncomputable def count (G : SimpleGraph V) := Nat.card {s : Set V // Maximal (Free G) s}
def Cover (G : SimpleGraph V) (s : Set V) := ∀ x y, G.Adj x y → x ∈ s ∨ y ∈ s

def Exact (G : SimpleGraph V) (n k t : ℕ) :=
  TF G ∧ Nat.card V = n ∧ count G = k ∧
  (∀ s, Cover G s → t ≤ s.ncard) ∧ ∃ s, Cover G s ∧ s.ncard = t

/-- An irredundant family of independent columns with a private vertex each. -/
structure Model (V I : Type) where
  G : SimpleGraph V
  col : I → Set V
  p : I → V
  priv : ∀ i j, p i ∈ col j ↔ i = j
  sep : ∀ x y, (∀ i, x ∈ col i ↔ y ∈ col i) → x = y
  free : ∀ i, Free G (col i)
  extn : ∀ s, Free G s → ∃ i, s ⊆ col i

namespace Model
variable (A : Model V I) (B : Model W J)

theorem maximal (i : I) : Maximal (Free A.G) (A.col i) := by
  refine ⟨A.free i, ?_⟩
  intro s hs hi
  obtain ⟨j,hj⟩ := A.extn s hs
  have e := (A.priv i j).mp (hj (hi ((A.priv i i).mpr rfl)))
  exact e.symm ▸ hj

theorem counted : count A.G = Nat.card I := by
  let f : I → {s : Set V // Maximal (Free A.G) s} := fun i => ⟨_,A.maximal i⟩
  suffices Function.Bijective f from (Nat.card_congr (Equiv.ofBijective f this)).symm
  constructor
  · intro i j h
    have e : A.col i = A.col j := congrArg Subtype.val h
    exact (A.priv i j).mp (e ▸ (A.priv i i).mpr rfl)
  · rintro ⟨s,hs⟩
    obtain ⟨i,hi⟩ := A.extn s hs.1
    exact ⟨i, Subtype.ext (Subset.antisymm (hs.2 (A.free i) hi) hi)⟩

theorem probe (x : V) (i : I) : x ∈ A.col i ↔ ¬ A.G.Adj x (A.p i) := by
  refine ⟨fun h => A.free i _ h _ ((A.priv i i).mpr rfl), fun h => ?_⟩
  have hf : Free A.G {x,A.p i} := by
    intro a ha b hb
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact A.G.loopless.irrefl _
    · exact h
    · exact fun e => h e.symm
    · exact A.G.loopless.irrefl _
  obtain ⟨j,hj⟩ := A.extn _ hf
  have e := (A.priv i j).mp (hj (by simp))
  subst j
  exact hj (by simp)

theorem tf : TF A.G := by
  intro x y h
  apply A.sep
  intro i
  rw [A.probe, A.probe]
  exact not_congr (show A.p i ∈ A.G.neighborSet x ↔ A.p i ∈ A.G.neighborSet y by rw [h])

def Size (a : ℕ) := (∀ i, (A.col i).ncard ≤ a) ∧ ∃ i, (A.col i).ncard = a

theorem exactCover [Finite V] {a : ℕ} (h : A.Size a) :
    Exact A.G (Nat.card V) (Nat.card I) (Nat.card V - a) := by
  refine ⟨A.tf, rfl, A.counted, ?_, ?_⟩
  · intro s hs
    have hf : Free A.G sᶜ := by
      intro x hx y hy e
      exact (hs x y e).elim hx hy
    obtain ⟨i,hi⟩ := A.extn _ hf
    have hl := (ncard_le_ncard hi).trans (h.1 i)
    have := ncard_add_ncard_compl s
    omega
  · obtain ⟨i,hi⟩ := h.2
    refine ⟨(A.col i)ᶜ, ?_, by rw [ncard_compl, hi]⟩
    intro x y e
    by_cases hx : x ∈ A.col i
    · exact Or.inr fun hy => A.free i _ hx _ hy e
    · exact Or.inl hx

def joinG : SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => A.G.Adj x y
    | .inr x, .inr y => B.G.Adj x y
    | _, _ => True
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact A.G.symm.symm _ _ h
    · trivial
    · trivial
    · exact B.G.symm.symm _ _ h
  loopless := by
    constructor
    rintro (x|x)
    · exact A.G.loopless.irrefl x
    · exact B.G.loopless.irrefl x

def join : Model (V ⊕ W) (I ⊕ J) where
  G := A.joinG B
  col := Sum.elim (fun i => Sum.inl '' A.col i) (fun j => Sum.inr '' B.col j)
  p := Sum.map A.p B.p
  priv := by
    rintro (i|i) (j|j) <;> simp [mem_image, A.priv, B.priv]
  sep := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (A.sep x y fun i => by simpa [mem_image] using h (.inl i))
    · obtain ⟨i,hi⟩ := A.extn {x} (by simp [Free])
      have hx := hi (mem_singleton x)
      simpa [hx, mem_image] using h (.inl i)
    · obtain ⟨i,hi⟩ := B.extn {x} (by simp [Free])
      have hx := hi (mem_singleton x)
      simpa [hx, mem_image] using h (.inr i)
    · exact congrArg Sum.inr (B.sep x y fun i => by simpa [mem_image] using h (.inr i))
  free := by
    rintro (i|i) _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    · exact A.free i x hx y hy
    · exact B.free i x hx y hy
  extn := by
    intro s hs
    by_cases h : ∃ x, Sum.inl x ∈ s
    · obtain ⟨x,hx⟩ := h
      obtain ⟨i,hi⟩ := A.extn (Sum.inl ⁻¹' s) (fun _ ha _ hb => hs _ ha _ hb)
      refine ⟨.inl i, ?_⟩
      rintro (y|y) hy
      · exact ⟨y, hi hy, rfl⟩
      · exact (hs _ hx _ hy trivial).elim
    · obtain ⟨i,hi⟩ := B.extn (Sum.inr ⁻¹' s) (fun _ ha _ hb => hs _ ha _ hb)
      refine ⟨.inr i, ?_⟩
      rintro (y|y) hy
      · exact (h ⟨y,hy⟩).elim
      · exact ⟨y,hi hy,rfl⟩

theorem joinSize [Finite V] [Finite W] {a b : ℕ} (ha : A.Size a) (hb : B.Size b) :
    (A.join B).Size (max a b) := by
  have l (i : I) : ((A.join B).col (.inl i)).ncard = (A.col i).ncard :=
    ncard_image_of_injective _ Sum.inl_injective
  have r (i : J) : ((A.join B).col (.inr i)).ncard = (B.col i).ncard :=
    ncard_image_of_injective _ Sum.inr_injective
  constructor
  · rintro (i|j)
    · exact (l i).le.trans ((ha.1 i).trans (le_max_left _ _))
    · exact (r j).le.trans ((hb.1 j).trans (le_max_right _ _))
  · obtain ⟨i,hi⟩ := ha.2
    obtain ⟨j,hj⟩ := hb.2
    rcases le_total a b with h|h
    · exact ⟨.inr j, by rw [r, hj, max_eq_right h]⟩
    · exact ⟨.inl i, by rw [l, hi, max_eq_left h]⟩
end Model

abbrev Part (n : ℕ) := Fin n ⊕ Set (Fin n)

def splitG (n : ℕ) : SimpleGraph (Part n) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr s | .inr s, .inl i => i ∈ s
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (i|s) (j|t) h
    · exact Ne.symm h
    all_goals exact h
  loopless := by
    constructor
    rintro (i|s)
    · exact fun h => h rfl
    · exact id

def column {n : ℕ} : Option (Fin n) → Set (Part n)
  | none => Set.range Sum.inr
  | some i => {x | ¬ (splitG n).Adj (.inl i) x}

def splitModel (n : ℕ) : Model (Part n) (Option (Fin n)) where
  G := splitG n
  col := column
  p
    | none => .inr univ
    | some i => .inl i
  priv := by
    rintro (_|i) (_|j) <;> simp [column, mem_range, splitG, eq_comm]
  sep := by
    rintro (i|s) (j|t) h
    · simpa [column, splitG] using h (some i)
    · simpa [column, mem_range] using h none
    · simpa [column, mem_range] using h none
    · apply congrArg Sum.inr
      ext i
      apply not_iff_not.mp
      simpa [column, splitG] using h (some i)
  free := by
    rintro (_|i)
    · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
      exact id
    · rintro (j|s) hx (k|t) hy <;> simp [column, splitG] at hx hy ⊢ <;> subst_vars <;> simp_all
  extn := by
    intro s hs
    by_cases h : ∃ i, Sum.inl i ∈ s
    · obtain ⟨i,hi⟩ := h
      exact ⟨some i, fun x hx => hs _ hi x hx⟩
    · refine ⟨none, ?_⟩
      rintro (i|t) hx
      · exact (h ⟨i,hx⟩).elim
      · exact ⟨t,rfl⟩

theorem setCard (n : ℕ) : Nat.card (Set (Fin n)) = 2^n := by
  simp [Nat.card_eq_fintype_card, Fintype.card_set]

theorem splitSize (n : ℕ) : (splitModel n).Size (2^n) := by
  have full : ((splitModel n).col none).ncard = 2^n := by
    change (Set.range (Sum.inr : Set (Fin n) → Part n)).ncard = _
    rw [Set.ncard_range_of_injective Sum.inr_injective, setCard]
  refine ⟨?_, none, full⟩
  rintro (_|i)
  · exact full.le
  let f : Part n → Set (Fin n) := Sum.elim (fun _ => univ) id
  have inj : Set.InjOn f (column (some i)) := by
    rintro (j|s) hj (k|t) hk h <;> simp [column, splitG, f] at hj hk h ⊢ <;>
      subst_vars <;> simp_all
  change (column (some i)).ncard ≤ _
  rw [← inj.ncard_image, ← setCard]
  exact ncard_le_card _

theorem partCard (n : ℕ) : Nat.card (Part n) = n + 2^n := by
  rw [Part, Nat.card_sum, Nat.card_fin, setCard]

theorem labels (n : ℕ) : Nat.card (Option (Fin n)) = n+1 := by
  simp [Nat.card_eq_fintype_card]

def pair (a b : ℕ) := (splitModel a).join (splitModel b)

theorem two (a b : ℕ) (h : a ≤ b) :
    Exact (pair a b).G (a + 2^a + (b + 2^b)) (a+1+(b+1)) (a+b+2^a) := by
  have e := ((splitModel a).join (splitModel b)).exactCover
    (Model.joinSize _ _ (splitSize a) (splitSize b))
  simp only [Nat.card_sum, Nat.card_fin, setCard, labels,
    max_eq_right (Nat.pow_le_pow_right (by decide : 0 < 2) h)] at e
  rw [show a + 2^a + (b + 2^b) - 2^b = a+b+2^a by rw [← Nat.add_assoc, Nat.add_sub_cancel]; ac_rfl] at e
  exact e

theorem lower (k : ℕ) (hk : 4 ≤ k) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (n t : ℕ),
      Exact G n k t ∧ 2^(k/2-1) ≤ t := by
  let a := k/2-1
  let b := k-k/2-1
  have e := two a b (by omega)
  rw [show a+1+(b+1) = k by omega] at e
  exact ⟨_, inferInstanceAs (Finite (Part a ⊕ Part b)), _, _, _, e, Nat.le_add_left _ _⟩

theorem boundary : Exact (pair 1 1).G 6 4 4 := two 1 1 le_rfl

theorem forty : Exact (pair 4 4).G 40 10 24 := two 4 4 le_rfl

theorem sixty :
    Exact ((pair 4 4).join (splitModel 4)).G 60 15 44 ∧
      44 - 15 > 60 / 2 - 3 := by
  have h := Model.joinSize _ _ (splitSize 4) (splitSize 4)
  have e := Model.exactCover _ (Model.joinSize _ _ h (splitSize 4))
  simp only [Nat.card_sum, Nat.card_fin, setCard, labels] at e
  exact ⟨e, by decide⟩

/-- No constant works, even after imposing an arbitrary threshold on k. -/
theorem beyondQuadratic (C N : ℕ) :
    ∃ a : ℕ, ∃ n k t : ℕ, Exact (pair a a).G n k t ∧ N ≤ k ∧ C*k^2 < t := by
  let m := 4*C+N
  let a := 3*m+6
  refine ⟨a, _, _, _, two a a le_rfl, by omega, ?_⟩
  have hm : m+1 ≤ 2^m := m.lt_two_pow_self
  have hk : a+1+(a+1) ≤ 14*2^m := by omega
  calc
    _ ≤ C*(14*2^m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
    _ = (196*C)*(2^m)^2 := by ring
    _ < (64*2^m)*(2^m)^2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by exact Nat.pow_pos (Nat.pow_pos (by decide)))
    _ = 2^a := by
      rw [show a = m*3+6 by omega, pow_add 2 (m*3) 6, pow_mul 2 m 3]
      ring
    _ ≤ _ := Nat.le_add_left _ _

#print axioms Twin.two
#print axioms Twin.boundary
#print axioms Twin.lower
#print axioms Twin.forty
#print axioms Twin.sixty
#print axioms Twin.beyondQuadratic
end Twin

namespace Twin
open Set
variable {V : Type} [Finite V] {G : SimpleGraph V}

abbrev MIS (G : SimpleGraph V) := {s : Set V // Maximal (Free G) s}

def support (G : SimpleGraph V) (x : V) : Set (MIS G) := {i | x ∈ i.val}

theorem extendFree {s : Set V} (h : Free G s) : ∃ i : MIS G, s ⊆ i.val := by
  obtain ⟨t,ht,hm⟩ := Finite.exists_le_maximal (p := Free G) h
  exact ⟨⟨t,hm⟩,ht⟩

theorem meet (x y : V) :
    ¬ G.Adj x y ↔ ∃ i : MIS G, x ∈ i.val ∧ y ∈ i.val := by
  constructor
  · intro h
    have hf : Free G {x,y} := by
      intro a ha b hb
      simp only [mem_insert_iff, mem_singleton_iff] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact G.loopless.irrefl _
      · exact h
      · exact fun e => h e.symm
      · exact G.loopless.irrefl _
    obtain ⟨i,hi⟩ := extendFree hf
    exact ⟨i,hi (by simp),hi (by simp)⟩
  · rintro ⟨i,hx,hy⟩
    exact i.property.1 x hx y hy

theorem supports (h : TF G) : Function.Injective (support G) := by
  intro x y he
  apply h
  ext z
  change G.Adj x z ↔ G.Adj y z
  apply not_iff_not.mp
  rw [meet, meet]
  change (∃ i, i ∈ support G x ∧ z ∈ i.val) ↔ ∃ i, i ∈ support G y ∧ z ∈ i.val
  rw [he]

theorem small (h : TF G) (X : Set V) (D : Set (MIS G))
    (sub : ∀ x ∈ X, support G x ⊆ D) : X.ncard ≤ 2^D.ncard := by
  rw [← ncard_image_of_injective X (supports h), ← ncard_powerset]
  refine ncard_le_ncard ?_
  rintro _ ⟨x,hx,rfl⟩
  exact sub x hx

/-- Cover a complete rectangle of edges using its smaller side. -/
theorem rectangle (h : TF G) (X Y : Set V) (e : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ∃ S : Set V, S.ncard ≤ 2^(count G / 2) ∧ (X ⊆ S ∨ Y ⊆ S) := by
  let D : Set (MIS G) := {i | ∃ x ∈ X, x ∈ i.val}
  have hx := small h X D (fun x ha _ hi => ⟨x,ha,hi⟩)
  have hy : Y.ncard ≤ 2^(Dᶜ).ncard := by
    apply small h
    intro y hb i hi hD
    obtain ⟨x,ha,hxi⟩ := hD
    exact i.property.1 x hxi y hi (e x ha y hb)
  have hd : D.ncard + (Dᶜ).ncard = count G := ncard_add_ncard_compl D
  by_cases b : D.ncard ≤ count G / 2
  · exact ⟨X,hx.trans (Nat.pow_le_pow_right (by decide) b),Or.inl Subset.rfl⟩
  · exact ⟨Y,hy.trans (Nat.pow_le_pow_right (by decide) (by omega)),Or.inr Subset.rfl⟩

/-- Extend y with all its non-neighbours in i. -/
theorem traceMIS (i : MIS G) (y : V) :
    ∃ j : MIS G, y ∈ j.val ∧ ∀ x ∈ i.val, x ∉ j.val → G.Adj x y := by
  have hf : Free G (insert y {x | x ∈ i.val ∧ ¬ G.Adj x y}) := by
    rintro a (rfl|⟨ha,ea⟩) b (rfl|⟨hb,eb⟩)
    · exact G.loopless.irrefl _
    · exact fun e => eb e.symm
    · exact ea
    · exact i.property.1 a ha b hb
  obtain ⟨j,hj⟩ := extendFree hf
  refine ⟨j,hj (by simp),?_⟩
  intro x hx hn
  by_contra he
  exact hn (hj (Or.inr ⟨hx,he⟩))

/-- The two-index proof, with direct covers in place of a maximal matching. -/
theorem upper (h : TF G) :
    ∃ S, Cover G S ∧ S.ncard ≤ (count G)^2 * 2^(count G / 2) := by
  classical
  let _ := Fintype.ofFinite (MIS G)
  let X := fun p : MIS G × MIS G => p.1.val \ p.2.val
  let Y := fun p : MIS G × MIS G => {y | ∀ x ∈ X p, G.Adj x y}
  choose s hs he using fun p => rectangle h (X p) (Y p) (fun x hx _ hy => hy x hx)
  refine ⟨⋃ p, s p, ?_, ?_⟩
  · intro x y e
    obtain ⟨i,hx,_⟩ := (meet (G := G) x x).mp (G.loopless.irrefl x)
    obtain ⟨j,hy,hj⟩ := traceMIS i y
    have ha : x ∈ X (i,j) := ⟨hx,fun hx' => j.property.1 _ hx' _ hy e⟩
    have hb : y ∈ Y (i,j) := fun z hz => hj z hz.1 hz.2
    rcases he (i,j) with l|r
    · exact Or.inl (mem_iUnion.mpr ⟨_,l ha⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨_,r hb⟩)
  · refine (ncard_iUnion_le_of_fintype s).trans ?_
    apply (Finset.sum_le_sum (s := Finset.univ) (fun p _ => hs p)).trans
    simp [count, MIS, Nat.card_eq_fintype_card, sq]

#print axioms Twin.upper
end Twin

namespace Twin
open Set
variable {V : Type} [Finite V] {G : SimpleGraph V}

/-- Mark every global coordinate whose restriction is locally maximal.
Multiple extensions of one local set are harmless. -/
def marks (G : SimpleGraph V) (U : Set V) : Set (MIS G) :=
  {m | ∀ x ∈ U, (∀ z ∈ U, z ∈ m.val → ¬ G.Adj x z) → x ∈ m.val}

omit [Finite V] in
theorem insertFree {T : Set V} {x : V} (h : Free G T)
    (hx : ∀ z ∈ T, ¬ G.Adj x z) : Free G (insert x T) := by
  rintro a (rfl|ha) b (rfl|hb)
  · exact G.loopless.irrefl _
  · exact hx _ hb
  · exact fun e => hx _ ha e.symm
  · exact h _ ha _ hb

theorem markExt {U T : Set V} (sub : T ⊆ U) (hf : Free G T) :
    ∃ m ∈ marks G U, T ⊆ m.val := by
  obtain ⟨L,ht,hl⟩ := Finite.exists_le_maximal
    (p := fun s => s ⊆ U ∧ Free G s) (a := T) ⟨sub,hf⟩
  obtain ⟨m,hm⟩ := extendFree hl.1.2
  refine ⟨m,?_,Subset.trans ht hm⟩
  intro x hx compat
  have ins := insertFree hl.1.2 (x := x) (fun z hz => compat z (hl.1.1 hz) (hm hz))
  have h : insert x L ⊆ L := hl.2 ⟨insert_subset hx hl.1.1,ins⟩ (subset_insert _ _)
  exact hm (h (mem_insert _ _))

def cell (i j m : MIS G) : Set V :=
  {x | x ∈ i.val ∧ ∀ z ∈ j.val, (z ∈ m.val ↔ ¬ G.Adj x z)}

theorem locate (i j : MIS G) {U : Set V} (hi : i.val ⊆ U) (hj : j.val ⊆ U)
    {x : V} (hx : x ∈ i.val) : ∃ m : marks G U, x ∈ cell i j m.val := by
  let T := {z | z ∈ j.val ∧ ¬ G.Adj x z}
  have hf : Free G T := fun a ha b hb => j.property.1 _ ha.1 _ hb.1
  obtain ⟨m,hm,hs⟩ := markExt (insert_subset (hi hx) (show T ⊆ U from fun _ hz => hj hz.1))
    (insertFree hf (x := x) (fun _ hz => hz.2))
  refine ⟨⟨m,hm⟩,hx,?_⟩
  intro z hz
  exact ⟨fun ha => m.property.1 x (hs (mem_insert _ _)) z ha,
    fun he => hs (Or.inr ⟨hz,he⟩)⟩

omit [Finite V] in
theorem same {i j m : MIS G} {x y : V} (hx : x ∈ cell i j m)
    (hy : y ∈ cell i j m) (z : V) (hz : z ∈ j.val) :
    ¬ G.Adj x z ↔ ¬ G.Adj y z := (hx.2 z hz).symm.trans (hy.2 z hz)

omit [Finite V] in
theorem agree {i j m : MIS G} {U : Set V} (hu : U ⊆ i.val ∪ j.val)
    (hi : i.val ⊆ U) {x y : V} (hx : x ∈ cell i j m) (hy : y ∈ cell i j m)
    {p : MIS G} (hp : p ∈ marks G U) (h : x ∈ p.val) : y ∈ p.val := by
  apply hp y (hi hy.1)
  intro z hz hzp
  rcases hu hz with ha|hb
  · exact i.property.1 y hy.1 z ha
  · exact (same hx hy z hb).mp (p.property.1 x h z hzp)

theorem residual (h : TF G) {i j m : MIS G} {U : Set V} (hu : U ⊆ i.val ∪ j.val)
    (hi : i.val ⊆ U) (D : Set (MIS G))
    (sub : ∀ x ∈ cell i j m, support G x \ marks G U ⊆ D) :
    (cell i j m).ncard ≤ 2^D.ncard := by
  let f := fun x => support G x \ marks G U
  have inj : InjOn f (cell i j m) := by
    intro x hx y hy e
    apply supports h
    ext p
    by_cases hp : p ∈ marks G U
    · exact ⟨agree hu hi hx hy hp, agree hu hi hy hx hp⟩
    · have he : p ∈ f x ↔ p ∈ f y := by rw [e]
      simpa [f,hp] using he
  rw [← inj.ncard_image, ← ncard_powerset]
  refine ncard_le_ncard ?_
  rintro _ ⟨x,hx,rfl⟩
  exact sub x hx

def CoversBetween (G : SimpleGraph V) (X Y S : Set V) :=
  ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → x ∈ S ∨ y ∈ S

theorem localCell (h : TF G) (i j m n : MIS G) :
    ∃ S : Set V, CoversBetween G (cell i j m) (cell j i n) S ∧
      S.ncard ≤ 2^((count G - (marks G (i.val ∪ j.val)).ncard)/2) := by
  let U := i.val ∪ j.val
  let R := (marks G U)ᶜ
  let X := cell i j m
  let Y := cell j i n
  by_cases e : ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y
  case neg =>
    exact ⟨∅,fun x hx y hy a => (e ⟨x,hx,y,hy,a⟩).elim, by simp⟩
  obtain ⟨x,hx,y,hy,a⟩ := e
  have cross : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v := by
    intro u hu v hv
    by_contra b
    have d := (same hu hx v hv.1).mp b
    have c := (same hv hy x hx.1).mp (fun f => d f.symm)
    exact c a.symm
  let D : Set (MIS G) := {p | p ∈ R ∧ ∃ x ∈ X, x ∈ p.val}
  have dx : X.ncard ≤ 2^D.ncard :=
    residual h Subset.rfl subset_union_left D (fun u hu _ hp => ⟨hp.2,u,hu,hp.1⟩)
  have dy : Y.ncard ≤ 2^(R \ D).ncard := by
    apply residual h (le_of_eq (union_comm _ _)) subset_union_right
    intro v hv p hp
    refine ⟨hp.2,?_⟩
    rintro ⟨_,u,hu,hu'⟩
    exact p.property.1 u hu' v hp.1 (cross u hu v hv)
  have size : (R \ D).ncard + D.ncard = count G - (marks G (i.val ∪ j.val)).ncard := by
    rw [ncard_sdiff_add_ncard_of_subset (show D ⊆ R from fun _ hp => hp.1)]
    exact ncard_compl _
  by_cases le : D.ncard ≤ (R \ D).ncard
  · exact ⟨X,fun _ hu _ _ _ => Or.inl hu, dx.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · exact ⟨Y,fun _ _ _ hv _ => Or.inr hv, dy.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem cost (t : ℕ) : t^2 ≤ 8*2^(t/2) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t < 7
    · interval_cases t <;> decide
    have e := ih (t-2) (by omega)
    rw [show t/2 = (t-2)/2 + 1 by omega, pow_succ 2 ((t-2)/2)]
    have ht : t = t-2+2 := by omega
    have h5 : 5 ≤ t-2 := by omega
    calc
      t^2 = (t-2+2)^2 := by rw [← ht]
      _ ≤ 2*(t-2)^2 := by nlinarith [Nat.mul_le_mul_left (t-2) h5]
      _ ≤ _ := by
        exact (Nat.mul_le_mul_left 2 e).trans_eq (by ac_rfl)

theorem localCover (h : TF G) (i j : MIS G) :
    ∃ S, CoversBetween G i.val j.val S ∧ S.ncard ≤ 8 * 2^(count G / 2) := by
  classical
  let U := i.val ∪ j.val
  let M := marks G U
  let _ := Fintype.ofFinite ↥M
  choose s hs hb using fun p : ↥M × ↥M => localCell h i j p.1.val p.2.val
  refine ⟨⋃ p, s p, ?_, ?_⟩
  · intro x hx y hy a
    obtain ⟨m,hm⟩ := locate i j (U := U) subset_union_left subset_union_right hx
    obtain ⟨n,hn⟩ := locate j i (U := U) subset_union_right subset_union_left hy
    exact (hs (m,n) x hm y hn a).imp (fun hx' => mem_iUnion.mpr ⟨_,hx'⟩)
      (fun hy' => mem_iUnion.mpr ⟨_,hy'⟩)
  · have le : M.ncard ≤ count G := ncard_le_card _
    calc
      _ ≤ _ := ncard_iUnion_le_of_fintype s
      _ ≤ ∑ _p : ↥M × ↥M, 2^((count G - M.ncard)/2) :=
        Finset.sum_le_sum (fun p _ => hb p)
      _ = M.ncard^2 * 2^((count G - M.ncard)/2) := by
        simp only [Finset.sum_const, Finset.card_univ, Nat.card_prod, smul_eq_mul,
          ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, sq]
      _ ≤ 8*2^(M.ncard/2)*2^((count G - M.ncard)/2) :=
        Nat.mul_le_mul_right _ (cost _)
      _ ≤ _ := by
        rw [mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

def light (G : SimpleGraph V) := {x | 12*(support G x).ncard < count G}

theorem lightBound (h : TF G) : (light G).ncard ≤ 2^(count G / 2 + 1) := by
  classical
  let _ := Fintype.ofFinite (MIS G)
  let k := count G
  let f := fun x => (support G x).toFinite.toFinset
  let L := (light G).toFinite.toFinset
  let w : Finset (MIS G) → ℕ := fun s => 8^(k-s.card)
  have inj : Function.Injective f := by
    intro x y he
    exact supports h (Set.Finite.toFinset_inj.mp he)
  have weight : (light G).ncard * 8^(k-k/12) ≤ 9^k := by
    calc
      _ = ∑ _s ∈ L.image f, (8:ℕ)^(k-k/12) := by
        rw [Finset.sum_const, Finset.card_image_of_injective _ inj, smul_eq_mul,
          ncard_eq_toFinset_card (light G)]
      _ ≤ ∑ s ∈ L.image f, w s := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
        have hx' : 12*(support G x).ncard < k := (Set.Finite.mem_toFinset _).mp hx
        rw [ncard_eq_toFinset_card] at hx'
        apply Nat.pow_le_pow_right (by decide : 0 < 8)
        dsimp [f]
        omega
      _ ≤ ∑ s : Finset (MIS G), w s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = 9^k := by
        have ck : Fintype.card (MIS G) = k := Nat.card_eq_fintype_card.symm
        simpa [ck,w] using Fintype.sum_pow_mul_eq_add_pow (MIS G) (1:ℕ) 8
  by_contra! bad
  have lt : 2^(k/2+1)*8^(k-k/12) < (light G).ncard * 8^(k-k/12) := Nat.mul_lt_mul_of_pos_right bad (Nat.pow_pos (by decide))
  have b : (2^(k/2+1)*8^(k-k/12))^4 < (9^k : ℕ)^4 :=
    Nat.pow_lt_pow_left (lt.trans_le weight) (by decide)
  apply (not_le_of_gt b)
  calc
    _ = ((9:ℕ)^4)^k := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ ((2:ℕ)^13)^k := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [← pow_mul, show (8:ℕ) = 2^3 by decide, ← pow_mul, ← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

open scoped Classical in
theorem indicator {A : Type} [Fintype A] (T : Set A) :
    T.ncard = ∑ a : A, if a ∈ T then (1:ℕ) else 0 := by
  classical
  rw [Finset.sum_boole, ncard_eq_toFinset_card, Nat.cast_id]
  congr 1
  ext
  simp

theorem popularBound {P : Type} [Fintype P] (s : P → Set V)
    (b : ℕ) (hb : ∀ p, (s p).ncard ≤ b) (hp : 0 < Fintype.card P) :
    {x | Fintype.card P ≤ 288*{p | x ∈ s p}.ncard}.ncard ≤ 288*b := by
  classical
  let _ := Fintype.ofFinite V
  let T := {x | Fintype.card P ≤ 288*{p | x ∈ s p}.ncard}
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    T.ncard * Fintype.card P = ∑ x : V, (if x ∈ T then 1 else 0) * Fintype.card P := by
      rw [indicator T, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ T <;> simp [hx]
    _ ≤ ∑ x : V, 288*{p | x ∈ s p}.ncard := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ T
      · simpa [hx] using (show Fintype.card P ≤ 288*{p | x ∈ s p}.ncard from hx)
      · simp [hx]
    _ = 288 * ∑ p : P, (s p).ncard := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [indicator]
      exact Finset.sum_comm
    _ ≤ 288 * ∑ _p : P, b := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p _ => hb p)
    _ = _ := by simp [mul_comm,mul_left_comm,mul_assoc]

/-- Every heavy edge receives enough votes across ordered pairs of MIS.
Thresholding the endpoint totals avoids a maximal matching. -/
theorem sharp (h : TF G) :
    ∃ S, Cover G S ∧ S.ncard ≤ 2306 * 2^(count G / 2) := by
  classical
  let _ := Fintype.ofFinite (MIS G)
  let k := count G
  let P := MIS G × MIS G
  have ck : Fintype.card P = k*k := by
    change Fintype.card (MIS G × MIS G) = _
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card]
    rfl
  obtain ⟨i,_⟩ := extendFree (G := G) (s := ∅) (by simp [Free])
  have hp : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨(i,i)⟩
  choose s hs hb using fun p : MIS G × MIS G => localCover h p.1 p.2
  let votes := fun x => {p | x ∈ s p}
  let T := {x | Fintype.card P ≤ 288*(votes x).ncard}
  have ht : T.ncard ≤ 288*(8*2^(k/2)) := popularBound s _ hb hp
  refine ⟨light G ∪ T,?_,?_⟩
  · intro x y e
    by_contra hn
    have no := not_or.mp hn
    have ax : k ≤ 12*(support G x).ncard := le_of_not_gt (fun l => no.1 (Or.inl l))
    have ay : k ≤ 12*(support G y).ncard := le_of_not_gt (fun l => no.2 (Or.inl l))
    have bx : 288*(votes x).ncard < Fintype.card P := lt_of_not_ge (fun l => no.1 (Or.inr l))
    have by' : 288*(votes y).ncard < Fintype.card P := lt_of_not_ge (fun l => no.2 (Or.inr l))
    have sub : support G x ×ˢ support G y ⊆ votes x ∪ votes y :=
      fun p hp' => hs p x hp'.1 y hp'.2 e
    have v := (ncard_le_ncard sub).trans (ncard_union_le _ _)
    rw [ncard_prod] at v
    rw [ck] at bx by'
    have m := Nat.mul_le_mul ax ay
    nlinarith only [m,v,bx,by']
  · refine (ncard_union_le _ _).trans ((Nat.add_le_add (lightBound h) ht).trans ?_)
    dsimp [k]
    rw [pow_succ]
    omega

#print axioms Twin.sharp
end Twin
