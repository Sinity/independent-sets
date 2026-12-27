import FixedSize.Pairs

/-!
# Paying for private pairs by exchanges of two vertices
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.TwoClass

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} (T : V → Prop)

/-- `v` pays for itself. The exception is a vertex outside `T` with two hits, both in `T`. -/
def Big (G : SimpleGraph V) (I : Finset V) (v : V) : Prop :=
  2 ≤ (hit G I v).card ∧ ¬ (¬ T v ∧ (hit G I v).card = 2 ∧ ∀ x ∈ hit G I v, T x)

/-- Direct payments. -/
def dir (G : SimpleGraph V) (γ : Finset V → ℝ) (I : Finset V) (v : V) : ℝ :=
  if Big T G I v then ∑ x ∈ hit G I v with T x, (cd G x : ℝ) * γ I else 0

/-- What an exchange can bring to the marked pair `(x, u)` when `j` was removed. -/
def rate (G : SimpleGraph V) (k : ℕ) (s : ℝ) (I : Finset V) (x u j : V) : ℝ :=
  s + if ∃ y ∈ hit G I x, y ≠ u ∧ ¬ T y ∧ j ∈ nb G y then ((k : ℝ) - 2) * s else 0

/-- Payments received by exchanges. -/
def recv (G : SimpleGraph V) (k : ℕ) (s : ℝ) (I : Finset V) (x : V) : ℝ :=
  if T x ∧ (hit G I x).card = 2 then
    ∑ u ∈ hit G I x with ¬ T u, ∑ j ∈ univ \ nb G x, rate T G k s I x u j else 0

/-- Admissible exchanges: `x, j` are replaced by `u, y`. -/
def Adm (G : SimpleGraph V) (I : Finset V) (x u y j : V) : Prop :=
  Down (G := G) T I x u ∧ y ∈ nb G x ∧ y ∉ nb G u ∧ j ∈ I.erase x ∧
    (hit G I y = {x} ∨ ¬ T y ∧ hit G I y = {x, j})

/-- The output of an exchange. -/
def out2 (I : Finset V) (x u y j : V) : Finset V := insert y (insert u ((I.erase x).erase j))

variable {T}

theorem Adm.facts {k : ℕ} {I : Finset V} {x u y j : V} (hI : I ∈ ind G k)
    (h : Adm T G I x u y j) : out2 I x u y j ∈ ind G k ∧ hit G (out2 I x u y j) x = {u, y} ∧
      u ≠ y ∧ j ∉ nb G x ∧ insert x (insert j (((out2 I x u y j).erase y).erase u)) = I := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  have hx : x ∈ hit G I u := h1 ▸ mem_singleton_self x
  obtain ⟨hxI, hxu⟩ := mem_hit.1 hx
  obtain ⟨hjx, hjI⟩ := mem_erase.1 h6
  have huy : u ≠ y := fun e => h5 (e ▸ self_mem_nb G u)
  have hy' : ∀ z ∈ hit G I y, z = x ∨ z = j := fun z hz => by
    rcases h7 with h | h
    · rw [h] at hz; exact Or.inl (mem_singleton.1 hz)
    · rw [h.2] at hz; simpa using hz
  have k2 : 2 ≤ k := by
    rw [← (mem_ind.1 hI).2]
    exact one_lt_card.2 ⟨x, hxI, j, hjI, hjx.symm⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 + 1 := ⟨k - 2, by omega⟩
  obtain ⟨a1, _⟩ := erase_ind hI hxI
  obtain ⟨a2, _⟩ := erase_ind a1 h6
  set K := (I.erase x).erase j with hK
  have KI : ∀ z ∈ K, z ∈ I ∧ z ≠ x ∧ z ≠ j := fun z hz => by
    obtain ⟨b1, b2⟩ := mem_erase.1 hz
    obtain ⟨b3, b4⟩ := mem_erase.1 b2
    exact ⟨b4, b3, b1⟩
  have e1 : hit G K u = ∅ := eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨b1, b2⟩ := mem_hit.1 hz
    have : z ∈ hit G I u := mem_hit.2 ⟨(KI z b1).1, b2⟩
    rw [h1, mem_singleton] at this
    exact (KI z b1).2.1 this
  obtain ⟨a3, a3'⟩ := insert_ind a2 e1
  have e2 : hit G (insert u K) y = ∅ := eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨b1, b2⟩ := mem_hit.1 hz
    rcases mem_insert.1 b1 with rfl | b1
    · exact h5 (mem_nb_comm.1 b2)
    · rcases hy' z (mem_hit.2 ⟨(KI z b1).1, b2⟩) with e | e
      · exact (KI z b1).2.1 e
      · exact (KI z b1).2.2 e
  obtain ⟨a4, a4'⟩ := insert_ind a3 e2
  refine ⟨a4, ?_, huy, fun h => hjx (hit_unique hI hjI hxI h), ?_⟩
  · ext z
    unfold out2
    rw [mem_hit, mem_insert, mem_insert, mem_insert, mem_singleton]
    constructor
    · rintro ⟨b | b | b, c⟩
      · exact Or.inr b
      · exact Or.inl b
      · exact absurd (hit_unique hI (KI z b).1 hxI c) (KI z b).2.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), mem_nb_comm.1 hxu⟩
      · exact ⟨Or.inl rfl, h4⟩
  · unfold out2
    rw [erase_insert a4', erase_insert a3', insert_erase h6, insert_erase hxI]

/-- The output, the centre, the mark and one removed vertex. -/
def outKey (q : Finset V × V × V × V × V) : Finset V × V × V × V :=
  (out2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2, q.2.1, q.2.2.1, q.2.2.2.2)

theorem outKey_inj {k : ℕ} {q q' : Finset V × V × V × V × V} (m1 : q.1 ∈ ind G k)
    (m2 : Adm T G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (m1' : q'.1 ∈ ind G k)
    (m2' : Adm T G q'.1 q'.2.1 q'.2.2.1 q'.2.2.2.1 q'.2.2.2.2) (he : outKey q = outKey q') :
    q = q' := by
  obtain ⟨I, x, u, y, j⟩ := q
  obtain ⟨I', x', u', y', j'⟩ := q'
  simp only [outKey, Prod.mk.injEq] at he m1 m2 m1' m2'
  obtain ⟨h1, rfl, rfl, rfl⟩ := he
  obtain ⟨_, f2, f3, _, f5⟩ := m2.facts m1
  obtain ⟨_, f2', f3', _, f5'⟩ := m2'.facts m1'
  have hyy : y = y' := by
    have : y ∈ ({u, y'} : Finset V) := by rw [← f2', ← h1, f2]; simp
    rcases mem_insert.1 this with h | h
    · exact absurd h.symm f3
    · exact mem_singleton.1 h
  subst hyy
  rw [← h1] at f5'
  rw [← f5, f5']

/-- All admissible exchanges. -/
def inputs (T : V → Prop) (G : SimpleGraph V) (k : ℕ) : Finset (Finset V × V × V × V × V) :=
  (ind G k ×ˢ univ).filter fun q => Adm T G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-- All places where an exchange can arrive. -/
def outputs (T : V → Prop) (G : SimpleGraph V) (k : ℕ) : Finset (Finset V × V × V × V) :=
  (ind G k ×ˢ univ).filter fun q => (T q.2.1 ∧ (hit G q.1 q.2.1).card = 2) ∧
    (q.2.2.1 ∈ hit G q.1 q.2.1 ∧ ¬ T q.2.2.1) ∧ q.2.2.2 ∉ nb G q.2.1

theorem mem_inputs {k : ℕ} {q : Finset V × V × V × V × V} : q ∈ inputs T G k ↔
    q.1 ∈ ind G k ∧ Adm T G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  rw [inputs, mem_filter, mem_product]
  exact and_congr_left fun _ => ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

theorem outKey_mem {k : ℕ} {q : Finset V × V × V × V × V} (m1 : q.1 ∈ ind G k)
    (m2 : Adm T G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : outKey q ∈ outputs T G k := by
  obtain ⟨f1, f2, f3, f4, _⟩ := m2.facts m1
  rw [outputs, mem_filter, mem_product]
  refine ⟨⟨f1, mem_univ _⟩, ⟨m2.1.2.1, ?_⟩, ⟨?_, m2.1.2.2⟩, f4⟩
  · exact (congrArg card f2).trans (card_pair f3)
  · exact f2.symm ▸ mem_insert_self _ _

variable (T)

theorem recv_eq (k : ℕ) (s : ℝ) (J : Finset V) (x : V) : recv T G k s J x =
    ∑ u, ∑ j, if (T x ∧ (hit G J x).card = 2) ∧ (u ∈ hit G J x ∧ ¬ T u) ∧ j ∉ nb G x then
      rate T G k s J x u j else 0 := by
  unfold recv
  by_cases h : T x ∧ (hit G J x).card = 2
  · have e1 : (hit G J x).filter (fun u => ¬ T u) =
        univ.filter (fun u => u ∈ hit G J x ∧ ¬ T u) := by ext; simp
    rw [ite_eq_left h, e1, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases h1 : u ∈ hit G J x ∧ ¬ T u
    · have e2 : univ \ nb G x = univ.filter (fun j => j ∉ nb G x) := by ext; simp
      rw [ite_eq_left h1, e2, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h2 : j ∈ nb G x
      · rw [ite_eq_right (not_not.2 h2), ite_eq_right fun h' => h'.2.2 h2]
      · rw [ite_eq_left h2, ite_eq_left ⟨h, h1, h2⟩]
    · rw [ite_eq_right h1]
      exact (sum_eq_zero fun j _ => ite_eq_right fun h' => h1 h'.2.1).symm
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun u _ => sum_eq_zero fun j _ => ite_eq_right fun h' => h h'.1).symm

section pay

variable {k : ℕ} (hk : 2 ≤ k) (γ : Finset V → ℝ) (s : ℝ) (h0 : ∀ I, 0 ≤ γ I)
  (hs : 0 ≤ s) (hγ : ∀ I ∈ ind G k, γ I ≤ ((k : ℝ) - 1) * s)
include hk h0

/-- The share moved by an exchange. -/
def share2 (G : SimpleGraph V) (k : ℕ) (γ : Finset V → ℝ) (I : Finset V) (x y : V) : ℝ :=
  if hit G I y = {x} then γ I / ((k : ℝ) - 1) else γ I

omit hk h0 in
theorem k_cast (hk : 2 ≤ k) : (2 : ℝ) ≤ k := by exact_mod_cast hk

theorem share2_nonneg (I : Finset V) (x y : V) : 0 ≤ share2 G k γ I x y := by
  unfold share2
  have := k_cast hk
  split_ifs
  · exact div_nonneg (h0 I) (by linarith)
  · exact h0 I

/-- Each choice of `y` is paid directly or by exchanges. -/
theorem choice {I : Finset V} (hI : I ∈ ind G k) {x u y : V} (hd : Down (G := G) T I x u)
    (hy : y ∈ nb G x) (hyu : y ∉ nb G u) :
    γ I ≤ (if Big T G I y then γ I else 0) +
      ∑ j, if Adm T G I x u y j then share2 G k γ I x y else 0 := by
  have k2 := k_cast hk
  have nn : ∀ j ∈ (univ : Finset V), 0 ≤ if Adm T G I x u y j then share2 G k γ I x y else 0 :=
    fun j _ => by split_ifs; exacts [share2_nonneg hk γ h0 I x y, le_rfl]
  by_cases hb : Big T G I y
  · rw [ite_eq_left hb]; linarith [sum_nonneg nn]
  rw [ite_eq_right hb, zero_add]
  have hx : x ∈ hit G I u := hd.1 ▸ mem_singleton_self x
  have hxI := (mem_hit.1 hx).1
  have hxy : x ∈ hit G I y := mem_hit.2 ⟨hxI, mem_nb_comm.1 hy⟩
  by_cases h1 : hit G I y = {x}
  · have e : ∑ j, (if Adm T G I x u y j then share2 G k γ I x y else 0) =
        ∑ j ∈ I.erase x, γ I / ((k : ℝ) - 1) := by
      rw [← sum_filter]
      refine sum_congr ?_ fun j _ => by rw [share2, ite_eq_left h1]
      ext j
      rw [mem_filter]
      exact ⟨fun h => h.2.2.2.2.1, fun h => ⟨mem_univ _, hd, hy, hyu, h, Or.inl h1⟩⟩
    have c : ((I.erase x).card : ℝ) = k - 1 := by
      rw [card_erase_of_mem hxI, (mem_ind.1 hI).2, Nat.cast_sub (by omega)]; simp
    rw [e, sum_const, nsmul_eq_mul, c, mul_div_cancel₀ _ (by linarith)]
  · have h2 : 2 ≤ (hit G I y).card := by
      by_contra h
      have p : 0 < (hit G I y).card := card_pos.2 ⟨x, hxy⟩
      obtain ⟨z, hz⟩ := card_eq_one.1 (by omega : (hit G I y).card = 1)
      rw [hz, mem_singleton] at hxy
      exact h1 (hxy ▸ hz)
    have h3 : ¬ T y ∧ (hit G I y).card = 2 ∧ ∀ x ∈ hit G I y, T x := by
      by_contra h
      exact hb ⟨h2, h⟩
    obtain ⟨j, hj⟩ := card_eq_one.1
      (by rw [card_erase_of_mem hxy, h3.2.1] : ((hit G I y).erase x).card = 1)
    have hj' : hit G I y = {x, j} := by rw [← hj, insert_erase hxy]
    have hjm := mem_erase.1 (hj ▸ mem_singleton_self j : j ∈ (hit G I y).erase x)
    have hA : Adm T G I x u y j :=
      ⟨hd, hy, hyu, mem_erase.2 ⟨hjm.1, (mem_hit.1 hjm.2).1⟩, Or.inr ⟨h3.1, hj'⟩⟩
    refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_univ j))
    rw [ite_eq_left hA, share2, ite_eq_right h1]

omit hk in
theorem direct_le (I : Finset V) :
    ∑ x, ∑ u, ∑ y, (if Down (G := G) T I x u ∧ y ∈ nb G x ∧ y ∉ nb G u ∧ Big T G I y
      then γ I else 0) ≤ ∑ v, dir T G γ I v := by
  have e (y : V) : dir T G γ I y =
      ∑ x, ∑ u, if (Big T G I y ∧ x ∈ hit G I y ∧ T x) ∧ u ∈ nb G x then γ I else 0 := by
    have : ∀ x, ∑ u, (if (Big T G I y ∧ x ∈ hit G I y ∧ T x) ∧ u ∈ nb G x then γ I else 0) =
        if Big T G I y ∧ x ∈ hit G I y ∧ T x then (cd G x : ℝ) * γ I else 0 := fun x => by
      by_cases h : Big T G I y ∧ x ∈ hit G I y ∧ T x
      · simp only [h, true_and, and_self, if_true]
        rw [← sum_filter, sum_const, nsmul_eq_mul, cd]
        congr 3
        ext; simp
      · simp only [h, false_and, if_false, sum_const_zero]
    simp only [this]
    unfold dir
    by_cases h : Big T G I y
    · simp only [h, true_and, if_true]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext; simp
    · simp [h]
  simp only [e]
  rw [sum_comm (γ := V) (f := fun y x => ∑ u, if (Big T G I y ∧ x ∈ hit G I y ∧ T x) ∧ u ∈ nb G x
    then γ I else 0)]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm (f := fun y u => if (Big T G I y ∧ x ∈ hit G I y ∧ T x) ∧ u ∈ nb G x
    then γ I else 0)]
  refine sum_le_sum fun u _ => sum_le_sum fun y _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · refine absurd ?_ h2
    obtain ⟨⟨a1, a2, _⟩, a4, _, a6⟩ := h1
    have hx := mem_hit.1 (a1 ▸ mem_singleton_self x : x ∈ hit G I u)
    exact ⟨⟨a6, mem_hit.2 ⟨hx.1, mem_nb_comm.1 a4⟩, a2⟩, mem_nb_comm.1 hx.2⟩
  · exact h0 I
  · exact le_rfl

omit hk h0 in
theorem rate_nonneg (hk : 2 ≤ k) (hs : 0 ≤ s) (I : Finset V) (x u j : V) :
    0 ≤ rate T G k s I x u j := by
  have := k_cast hk
  unfold rate
  refine add_nonneg hs ?_
  split_ifs
  · exact mul_nonneg (by linarith) hs
  · exact le_rfl

omit h0 in
include hγ hs in
/-- The share moved is at most the rate at the output. -/
theorem share_rate {I : Finset V} {x u y j : V} (hI : I ∈ ind G k) (h : Adm T G I x u y j) :
    share2 G k γ I x y ≤ rate T G k s (out2 I x u y j) x u j := by
  have k2 := k_cast hk
  obtain ⟨_, f2, f3, _, _⟩ := h.facts hI
  have g := hγ I hI
  have t : 0 ≤ ((k : ℝ) - 2) * s := mul_nonneg (by linarith) hs
  by_cases a : hit G I y = {x}
  · have l : γ I / ((k : ℝ) - 1) ≤ s := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [share2, ite_eq_left a, rate]
    split_ifs <;> linarith
  · obtain ⟨c1, c2⟩ := h.2.2.2.2.resolve_left a
    have hj : j ∈ nb G y :=
      (mem_hit.1 (c2 ▸ mem_insert_of_mem (mem_singleton_self j) : j ∈ hit G I y)).2
    rw [share2, ite_eq_right a, rate, ite_eq_left ⟨y, by rw [f2]; simp, f3.symm, c1, hj⟩]
    linarith

omit hk h0 in
theorem flat_in : ∑ I ∈ ind G k, ∑ x, ∑ u, ∑ y, ∑ j,
      (if Adm T G I x u y j then share2 G k γ I x y else 0) =
    ∑ q ∈ inputs T G k, share2 G k γ q.1 q.2.1 q.2.2.2.1 := by
  rw [inputs, sum_filter, sum_product]
  refine sum_congr rfl fun I _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]

omit hk h0 in
theorem flat_out : ∑ J ∈ ind G k, ∑ x, recv T G k s J x =
    ∑ q ∈ outputs T G k, rate T G k s q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rw [outputs, sum_filter, sum_product]
  refine sum_congr rfl fun J _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, recv_eq]

include hs hγ in
theorem transfer_le :
    ∑ I ∈ ind G k, ∑ x, ∑ u, ∑ y, ∑ j, (if Adm T G I x u y j then share2 G k γ I x y else 0) ≤
      ∑ J ∈ ind G k, ∑ x, recv T G k s J x := by
  rw [flat_in, flat_out]
  have inj : Set.InjOn outKey (inputs T G k : Set (Finset V × V × V × V × V)) :=
    fun q hq q' hq' he =>
      outKey_inj (mem_inputs.1 hq).1 (mem_inputs.1 hq).2 (mem_inputs.1 hq').1 (mem_inputs.1 hq').2 he
  calc ∑ q ∈ inputs T G k, share2 G k γ q.1 q.2.1 q.2.2.2.1
      ≤ ∑ q ∈ inputs T G k,
          rate T G k s (outKey q).1 (outKey q).2.1 (outKey q).2.2.1 (outKey q).2.2.2 :=
        sum_le_sum fun q hq =>
          share_rate T hk γ s hs hγ (mem_inputs.1 hq).1 (mem_inputs.1 hq).2
    _ = ∑ q ∈ (inputs T G k).image outKey, rate T G k s q.1 q.2.1 q.2.2.1 q.2.2.2 :=
        (sum_image (f := fun q : Finset V × V × V × V => rate T G k s q.1 q.2.1 q.2.2.1 q.2.2.2)
          inj).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => rate_nonneg T s hk hs _ _ _ _
        intro r hr
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
        obtain ⟨m1, m2⟩ := mem_inputs.1 hq
        exact outKey_mem m1 m2

include hs hγ in
/-- **All costs are paid.** -/
theorem pairs_pay (δ : ℝ) (hδ : ∀ x u, T x → ¬ T u → δ ≤ ((nb G x \ nb G u).card : ℝ)) :
    ∑ I ∈ ind G k, ∑ x, ∑ u, (if Down (G := G) T I x u then δ * γ I else 0) ≤
      ∑ I ∈ ind G k, ∑ v, (dir T G γ I v + recv T G k s I v) := by
  have t := transfer_le T hk γ s h0 hs hγ
  have d := sum_le_sum fun I (_ : I ∈ ind G k) => direct_le (G := G) T γ h0 I
  refine le_trans ?_ (le_trans (add_le_add d t) (le_of_eq ?_))
  swap
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun I _ => sum_add_distrib.symm
  rw [← sum_add_distrib]
  refine sum_le_sum fun I hI => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  by_cases hd : Down (G := G) T I x u
  · rw [ite_eq_left hd]
    calc δ * γ I ≤ (nb G x \ nb G u).card * γ I :=
          mul_le_mul_of_nonneg_right (hδ x u hd.2.1 hd.2.2) (h0 I)
      _ = ∑ y ∈ nb G x \ nb G u, γ I := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ nb G x \ nb G u, ((if Down (G := G) T I x u ∧ y ∈ nb G x ∧ y ∉ nb G u ∧
            Big T G I y then γ I else 0) +
            ∑ j, if Adm T G I x u y j then share2 G k γ I x y else 0) := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
          have := choice T hk γ h0 hI hd y1 y2
          simpa only [hd, y1, y2, true_and, not_false_eq_true] using this
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => add_nonneg ?_ ?_
          · split_ifs; exacts [h0 I, le_rfl]
          · exact sum_nonneg fun j _ => by
              split_ifs; exacts [share2_nonneg hk γ h0 I x y, le_rfl]
  · rw [ite_eq_right hd]
    refine sum_nonneg fun y _ => add_nonneg ?_ ?_
    · split_ifs; exacts [h0 I, le_rfl]
    · exact sum_nonneg fun j _ => by
        split_ifs; exacts [share2_nonneg hk γ h0 I x y, le_rfl]

end pay

end FixedSize.TwoClass
