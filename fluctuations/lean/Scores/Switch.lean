import Statistics.ClawFree

/-!
# Switching stars between two independent copies

`I` and `J` are independent copies of the hard-core set. For a vertex `i` and an independent set
`T` of neighbors of `i`, put `S = {i} ∪ T`. On the event that one copy meets `N[S]` exactly in `i`
and the other exactly in `T`, exchanging the two parts preserves the weight. Distinct sets `S` give
orthogonal contributions to `f(I) - f(J)`, hence a lower bound for the variance of every score.
-/

open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]

/-- closed neighborhood of a set. -/
def nbs (G : SimpleGraph V) (A : Finset V) : Finset V := A.biUnion (nb G)

/-- unnormalized weight of the independent sets which avoid `A`. -/
def av (G : SimpleGraph V) (x : V → ℝ) (A : Finset V) : ℝ :=
  S G x (fun J => Disjoint J A) (fun _ => 1)

theorem mem_nbs {G : SimpleGraph V} {A : Finset V} {v : V} :
    v ∈ nbs G A ↔ ∃ u ∈ A, v ∈ nb G u := by simp [nbs]

theorem subset_nbs (G : SimpleGraph V) (A : Finset V) : A ⊆ nbs G A :=
  fun v hv => mem_nbs.2 ⟨v, hv, self_mem_nb G v⟩

/-- Sets with prescribed trace `U` on a set `A` containing `N[U]`. -/
theorem S_trace (G : SimpleGraph V) (x : V → ℝ) {U A : Finset V} (hU : Indep G U)
    (hA : nbs G U ⊆ A) (f : Finset V → ℝ) :
    S G x (fun I => I ∩ A = U) f =
      wt x U * S G x (fun J => Disjoint J A) (fun J => f (J ∪ U)) := by
  have hUA : U ⊆ A := (subset_nbs G U).trans hA
  rw [S, S, mul_sum]
  symm
  apply sum_nbij' (fun J => J ∪ U) (fun I => I \ U)
  · intro J hJ
    simp only [mem_filter, mem_univ, true_and] at hJ ⊢
    obtain ⟨hi, hd⟩ := hJ
    have hno : ∀ a ∈ J, ∀ b ∈ U, ¬ G.Adj a b := fun a ha b hb hab =>
      disjoint_left.1 hd ha (hA (mem_nbs.2 ⟨b, hb, mem_nb.2 (Or.inr hab.symm)⟩))
    constructor
    · intro a ha b hb hab
      rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
      · exact hi a ha b hb hab
      · exact hno a ha b hb hab
      · exact hno b hb a ha hab.symm
      · exact hU a ha b hb hab
    · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hd, empty_union,
        inter_eq_left.2 hUA]
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI ⊢
    obtain ⟨hi, ht⟩ := hI
    refine ⟨fun a ha b hb => hi a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1, ?_⟩
    rw [disjoint_left]
    intro a ha haA
    exact (mem_sdiff.1 ha).2 (ht ▸ mem_inter.2 ⟨(mem_sdiff.1 ha).1, haA⟩)
  · intro J hJ
    simp only [mem_filter, mem_univ, true_and] at hJ
    exact union_sdiff_cancel_right (hJ.2.mono_right hUA)
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI
    exact sdiff_union_of_subset (hI.2 ▸ inter_subset_left)
  · intro J hJ
    simp only [mem_filter, mem_univ, true_and] at hJ
    rw [wt, wt, wt, prod_union (hJ.2.mono_right hUA)]
    ring

theorem S_ite' (G : SimpleGraph V) (x : V → ℝ) (Q : Finset V → Prop) [DecidablePred Q]
    (f : Finset V → ℝ) :
    S G x (fun _ => True) (fun I => if Q I then f I else 0) = S G x Q f := by
  rw [S_def, S_def]
  apply sum_congr rfl
  intro I _
  by_cases h1 : Indep G I <;> by_cases h3 : Q I <;> simp [h1, h3]

theorem S_ite_and (G : SimpleGraph V) (x : V → ℝ) (P Q : Finset V → Prop) [DecidablePred Q]
    (f : Finset V → ℝ) :
    S G x P (fun I => if Q I then f I else 0) = S G x (fun I => P I ∧ Q I) f := by
  rw [S_def, S_def]
  apply sum_congr rfl
  intro I _
  by_cases h1 : Indep G I <;> by_cases h2 : P I <;> by_cases h3 : Q I <;> simp [h1, h2, h3]

/-! ### two copies -/

/-- Weighted sum over two copies. -/
def D2 (G : SimpleGraph V) (x : V → ℝ) (Φ : Finset V → Finset V → ℝ) : ℝ :=
  S G x (fun _ => True) (fun I => S G x (fun _ => True) (fun J => Φ I J))

section D2
variable (G : SimpleGraph V) (x : V → ℝ)

theorem D2_congr {Φ Ψ : Finset V → Finset V → ℝ} (h : ∀ I J, Φ I J = Ψ I J) :
    D2 G x Φ = D2 G x Ψ := by
  have : Φ = Ψ := by funext I J; exact h I J
  rw [this]

theorem D2_add (Φ Ψ : Finset V → Finset V → ℝ) :
    D2 G x (fun I J => Φ I J + Ψ I J) = D2 G x Φ + D2 G x Ψ := by
  simp only [D2, S_add]

theorem D2_sub (Φ Ψ : Finset V → Finset V → ℝ) :
    D2 G x (fun I J => Φ I J - Ψ I J) = D2 G x Φ - D2 G x Ψ := by
  simp only [D2, S_sub]

theorem D2_const_mul (Φ : Finset V → Finset V → ℝ) (c : ℝ) :
    D2 G x (fun I J => c * Φ I J) = c * D2 G x Φ := by
  simp only [D2, S_const_mul]

theorem D2_sum {ι : Type*} (F : Finset ι) (Φ : ι → Finset V → Finset V → ℝ) :
    D2 G x (fun I J => ∑ q ∈ F, Φ q I J) = ∑ q ∈ F, D2 G x (Φ q) := by
  simp only [D2, S_sum]

theorem D2_nonneg (hx : ∀ v, 0 ≤ x v) {Φ : Finset V → Finset V → ℝ} (h : ∀ I J, 0 ≤ Φ I J) :
    0 ≤ D2 G x Φ :=
  S_nonneg hx fun I _ _ => S_nonneg hx fun J _ _ => h I J

theorem D2_prod (f g : Finset V → ℝ) :
    D2 G x (fun I J => f I * g J) =
      S G x (fun _ => True) f * S G x (fun _ => True) g := by
  simp only [D2, S_const_mul, S_mul_const]

/-- prescribed traces in both copies. -/
theorem D2_trace {U U' A : Finset V} (hU : Indep G U) (hU' : Indep G U') (hA : nbs G U ⊆ A)
    (hA' : nbs G U' ⊆ A) (Φ : Finset V → Finset V → ℝ) :
    D2 G x (fun I J => if I ∩ A = U ∧ J ∩ A = U' then Φ I J else 0) =
      wt x U * wt x U' * S G x (fun I => Disjoint I A) (fun I =>
        S G x (fun J => Disjoint J A) (fun J => Φ (I ∪ U) (J ∪ U'))) := by
  have h1 : ∀ I : Finset V, S G x (fun _ => True)
      (fun J => if I ∩ A = U ∧ J ∩ A = U' then Φ I J else 0) =
      if I ∩ A = U then S G x (fun J => J ∩ A = U') (Φ I) else 0 := by
    intro I
    by_cases h : I ∩ A = U
    · simp only [h, true_and, ite_true]
      rw [S_ite']
    · simp only [h, false_and, ite_false]
      have := S_const_mul G x (fun _ => True) (fun _ => (0 : ℝ)) 0
      simpa using this
  rw [D2]
  simp only [h1]
  rw [S_ite']
  rw [S_trace G x hU hA]
  simp only [S_trace G x hU' hA', S_const_mul]
  ring
end D2

/-! ### stars -/

/-- `T` is an independent set of neighbors of `i`. -/
def Star (G : SimpleGraph V) (q : V × Finset V) : Prop := (∀ j ∈ q.2, G.Adj q.1 j) ∧ Indep G q.2

/-- the vertices of a star. -/
def body (q : V × Finset V) : Finset V := insert q.1 q.2

/-- which copy holds the center, as a sign; zero if the star is not a component. -/
def sgn (G : SimpleGraph V) (q : V × Finset V) (I J : Finset V) : ℝ :=
  (if I ∩ nbs G (body q) = {q.1} ∧ J ∩ nbs G (body q) = q.2 then 1 else 0) -
    (if I ∩ nbs G (body q) = q.2 ∧ J ∩ nbs G (body q) = {q.1} then 1 else 0)

theorem indep_single (G : SimpleGraph V) (i : V) : Indep G {i} := by
  intro a ha b hb
  rw [mem_singleton] at ha hb
  subst ha; subst hb
  exact G.irrefl

theorem Star.center_notMem {G : SimpleGraph V} {q : V × Finset V} (h : Star G q) : q.1 ∉ q.2 :=
  fun hi => G.irrefl (h.1 _ hi)

theorem nbs_mono (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) : nbs G A ⊆ nbs G B :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- pairing with a sign is a difference over the two orientations. -/
theorem D2_sgn (G : SimpleGraph V) (x : V → ℝ) {q : V × Finset V} (h : Star G q)
    (Φ : Finset V → Finset V → ℝ) :
    D2 G x (fun I J => sgn G q I J * Φ I J) =
      x q.1 * wt x q.2 * S G x (fun I => Disjoint I (nbs G (body q))) (fun I =>
        S G x (fun J => Disjoint J (nbs G (body q)))
          (fun J => Φ (I ∪ {q.1}) (J ∪ q.2) - Φ (I ∪ q.2) (J ∪ {q.1}))) := by
  have hc : nbs G {q.1} ⊆ nbs G (body q) := nbs_mono G (by simp [body])
  have ht : nbs G q.2 ⊆ nbs G (body q) := nbs_mono G (subset_insert _ _)
  have e : ∀ I J, sgn G q I J * Φ I J =
      (if I ∩ nbs G (body q) = {q.1} ∧ J ∩ nbs G (body q) = q.2 then Φ I J else 0) -
      (if I ∩ nbs G (body q) = q.2 ∧ J ∩ nbs G (body q) = {q.1} then Φ I J else 0) := by
    intro I J
    rw [sgn, sub_mul]
    congr 1 <;> split_ifs <;> simp
  rw [D2_congr G x e, D2_sub, D2_trace G x (indep_single G _) h.2 hc ht,
    D2_trace G x h.2 (indep_single G _) ht hc]
  simp only [S_sub]
  have hw : wt x {q.1} = x q.1 := by simp [wt]
  rw [hw]
  ring

/-- `U` meets the closed neighborhoods of two connected stars in the stars themselves. -/
theorem body_sub {G : SimpleGraph V} {q r : V × Finset V} (hr : Star G r)
    {U : Finset V} (hq : U ∩ nbs G (body q) = body q)
    (hU : U ∩ nbs G (body r) = body r) {v : V} (hv : v ∈ body q) (hv' : v ∈ body r) :
    body r ⊆ body q := by
  have hrU : ∀ a ∈ body r, a ∈ U := fun a ha => by
    rw [← hU] at ha; exact (mem_inter.1 ha).1
  have step : ∀ a ∈ body r, ∀ b ∈ body q, G.Adj b a → a ∈ body q := fun a ha b hb hab => by
    rw [← hq]
    exact mem_inter.2 ⟨hrU a ha, mem_nbs.2 ⟨b, hb, mem_nb.2 (Or.inr hab)⟩⟩
  have hcen : r.1 ∈ body q := by
    rcases mem_insert.1 hv' with h | h
    · rwa [← h]
    · exact step _ (mem_insert_self _ _) v hv (hr.1 v h).symm
  intro a ha
  rcases mem_insert.1 ha with h | h
  · rwa [h]
  · exact step a ha _ hcen (hr.1 a h)

theorem body_eq {G : SimpleGraph V} {q r : V × Finset V} (hs : Star G q) (hr : Star G r)
    {U : Finset V} (hq : U ∩ nbs G (body q) = body q) (hU : U ∩ nbs G (body r) = body r)
    (hne : ¬ Disjoint (body q) (nbs G (body r))) : body q = body r := by
  rw [not_disjoint_iff] at hne
  obtain ⟨v, hv, hv'⟩ := hne
  have hvU : v ∈ U := by rw [← hq] at hv; exact (mem_inter.1 hv).1
  have hvr : v ∈ body r := by rw [← hU]; exact mem_inter.2 ⟨hvU, hv'⟩
  exact (body_sub hs hU hq hvr hv).antisymm (body_sub hr hq hU hv hvr)

theorem sgn_ne_zero {G : SimpleGraph V} {r : V × Finset V} {I J : Finset V}
    (h : sgn G r I J ≠ 0) : (I ∪ J) ∩ nbs G (body r) = body r := by
  rw [union_inter_distrib_right]
  by_cases h1 : I ∩ nbs G (body r) = {r.1} ∧ J ∩ nbs G (body r) = r.2
  · rw [h1.1, h1.2]; rfl
  · by_cases h2 : I ∩ nbs G (body r) = r.2 ∧ J ∩ nbs G (body r) = {r.1}
    · rw [h2.1, h2.2, union_comm]; rfl
    · exact (h (by rw [sgn, ite_eq_right h1, ite_eq_right h2, sub_zero])).elim

/-- a sign is unchanged when a different component is switched. -/
theorem sgn_switch {G : SimpleGraph V} {q r : V × Finset V} (hq : Star G q) (hr : Star G r)
    (hne : body q ≠ body r) {I J : Finset V} (hI : Disjoint I (nbs G (body q)))
    (hJ : Disjoint J (nbs G (body q))) :
    sgn G r (I ∪ {q.1}) (J ∪ q.2) = sgn G r (I ∪ q.2) (J ∪ {q.1}) := by
  have hU : (I ∪ J ∪ body q) ∩ nbs G (body q) = body q := by
    rw [union_inter_distrib_right, union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hI,
      disjoint_iff_inter_eq_empty.1 hJ, inter_eq_left.2 (subset_nbs G _)]
    simp
  by_cases hd : Disjoint (body q) (nbs G (body r))
  · have h1 : ({q.1} : Finset V) ∩ nbs G (body r) = ∅ :=
      disjoint_iff_inter_eq_empty.1 (hd.mono_left (by simp [body]))
    have h2 : q.2 ∩ nbs G (body r) = ∅ :=
      disjoint_iff_inter_eq_empty.1 (hd.mono_left (subset_insert _ _))
    simp only [sgn, union_inter_distrib_right, h1, h2, union_empty]
  · have key : ∀ A B : Finset V, A ∪ B = I ∪ J ∪ body q → sgn G r A B = 0 := by
      intro A B hAB
      by_contra h
      have := sgn_ne_zero h
      rw [hAB] at this
      exact hne (body_eq hq hr hU this hd)
    rw [key _ _ (by ext a; simp only [mem_union, body, mem_insert, mem_singleton]; tauto),
      key _ _ (by ext a; simp only [mem_union, body, mem_insert, mem_singleton]; tauto)]

theorem sgn_self {G : SimpleGraph V} {q : V × Finset V} (hq : Star G q) {I J : Finset V}
    (hI : Disjoint I (nbs G (body q))) (hJ : Disjoint J (nbs G (body q))) :
    sgn G q (I ∪ {q.1}) (J ∪ q.2) - sgn G q (I ∪ q.2) (J ∪ {q.1}) = 2 := by
  have h1 : ({q.1} : Finset V) ∩ nbs G (body q) = {q.1} :=
    inter_eq_left.2 (Subset.trans (by simp [body]) (subset_nbs G _))
  have h2 : q.2 ∩ nbs G (body q) = q.2 :=
    inter_eq_left.2 (Subset.trans (subset_insert _ _) (subset_nbs G _))
  have hn : ({q.1} : Finset V) ≠ q.2 := fun h =>
    hq.center_notMem (h ▸ mem_singleton_self _)
  simp only [sgn, union_inter_distrib_right, h1, h2, disjoint_iff_inter_eq_empty.1 hI,
    disjoint_iff_inter_eq_empty.1 hJ, empty_union]
  simp [hn, hn.symm]
  norm_num

/-- the mass of a star, not normalized. -/
def mass (G : SimpleGraph V) (x : V → ℝ) (q : V × Finset V) : ℝ :=
  x q.1 * wt x q.2 * av G x (nbs G (body q)) ^ 2

theorem S_S_const (G : SimpleGraph V) (x : V → ℝ) (A : Finset V) (c : ℝ) :
    S G x (fun I => Disjoint I A) (fun _ => S G x (fun J => Disjoint J A) (fun _ => c)) =
      av G x A ^ 2 * c := by
  have : ∀ d : ℝ, S G x (fun J => Disjoint J A) (fun _ => d) = av G x A * d := by
    intro d
    rw [av, ← S_mul_const]
    simp
  rw [this c, this]
  ring

/-- **Switching bound.** For stars with distinct vertex sets, the unnormalized variance of a score
is at least the sum of the masses times the squared alternating scores. -/
theorem switching (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (c : V → ℝ)
    (F : Finset (V × Finset V)) (hF : ∀ q ∈ F, Star G q)
    (hinj : ∀ q ∈ F, ∀ r ∈ F, body q = body r → q = r) :
    ∑ q ∈ F, mass G x q * (c q.1 - ∑ j ∈ q.2, c j) ^ 2 ≤
      Z G x * S G x (fun _ => True) (fun I => (∑ v ∈ I, c v) ^ 2) -
        S G x (fun _ => True) (fun I => ∑ v ∈ I, c v) ^ 2 := by
  let f : Finset V → ℝ := fun I => ∑ v ∈ I, c v
  let k : V × Finset V → ℝ := fun q => c q.1 - ∑ j ∈ q.2, c j
  let g : Finset V → Finset V → ℝ := fun I J => ∑ q ∈ F, k q * sgn G q I J
  have fu : ∀ (q : V × Finset V) (I A : Finset V), Disjoint I (nbs G (body q)) → A ⊆ body q →
      f (I ∪ A) = f I + ∑ v ∈ A, c v := fun q I A hI hA =>
    sum_union (hI.mono_right (hA.trans (subset_nbs G _)))
  -- the score difference against one sign
  have h3 : ∀ q ∈ F, D2 G x (fun I J => sgn G q I J * (f I - f J)) = 2 * (mass G x q * k q) := by
    intro q hq
    rw [D2_sgn G x (hF q hq)]
    have : S G x (fun I => Disjoint I (nbs G (body q))) (fun I =>
        S G x (fun J => Disjoint J (nbs G (body q)))
          (fun J => (f (I ∪ {q.1}) - f (J ∪ q.2)) - (f (I ∪ q.2) - f (J ∪ {q.1})))) =
        S G x (fun I => Disjoint I (nbs G (body q))) (fun _ =>
          S G x (fun J => Disjoint J (nbs G (body q))) (fun _ => 2 * k q)) := by
      refine S_congr (fun _ _ => Iff.rfl) fun I _ hI => S_congr (fun _ _ => Iff.rfl) fun J _ hJ => ?_
      rw [fu q I _ hI (by simp [body]), fu q J _ hJ (subset_insert _ _),
        fu q I _ hI (subset_insert _ _), fu q J _ hJ (by simp [body])]
      simp only [sum_singleton, k]
      ring
    rw [this, S_S_const, mass]
    ring
  -- signs are orthogonal
  have h4 : ∀ q ∈ F, ∀ r ∈ F, D2 G x (fun I J => sgn G q I J * sgn G r I J) =
      if q = r then 2 * mass G x q else 0 := by
    intro q hq r hr
    rw [D2_sgn G x (hF q hq)]
    split_ifs with h
    · subst h
      have : S G x (fun I => Disjoint I (nbs G (body q))) (fun I =>
          S G x (fun J => Disjoint J (nbs G (body q)))
            (fun J => sgn G q (I ∪ {q.1}) (J ∪ q.2) - sgn G q (I ∪ q.2) (J ∪ {q.1}))) =
          S G x (fun I => Disjoint I (nbs G (body q))) (fun _ =>
            S G x (fun J => Disjoint J (nbs G (body q))) (fun _ => 2)) :=
        S_congr (fun _ _ => Iff.rfl) fun I _ hI => S_congr (fun _ _ => Iff.rfl) fun J _ hJ =>
          sgn_self (hF q hq) hI hJ
      rw [this, S_S_const, mass]
      ring
    · have : S G x (fun I => Disjoint I (nbs G (body q))) (fun I =>
          S G x (fun J => Disjoint J (nbs G (body q)))
            (fun J => sgn G r (I ∪ {q.1}) (J ∪ q.2) - sgn G r (I ∪ q.2) (J ∪ {q.1}))) =
          S G x (fun I => Disjoint I (nbs G (body q))) (fun _ =>
            S G x (fun J => Disjoint J (nbs G (body q))) (fun _ => 0)) :=
        S_congr (fun _ _ => Iff.rfl) fun I _ hI => S_congr (fun _ _ => Iff.rfl) fun J _ hJ =>
          sub_eq_zero.2 (sgn_switch (hF q hq) (hF r hr) (fun hb => h (hinj q hq r hr hb)) hI hJ)
      rw [this, S_S_const]
      ring
  have h0 : 0 ≤ D2 G x (fun I J => ((f I - f J) - g I J) ^ 2) :=
    D2_nonneg G x hx fun _ _ => sq_nonneg _
  have hcross : D2 G x (fun I J => g I J * (f I - f J)) = 2 * ∑ q ∈ F, mass G x q * k q ^ 2 := by
    rw [D2_congr G x (Ψ := fun I J => ∑ q ∈ F, k q * (sgn G q I J * (f I - f J)))
      (fun I J => by simp only [g, sum_mul, mul_assoc]), D2_sum, mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [D2_const_mul, h3 q hq]; ring
  have hsq : D2 G x (fun I J => g I J * g I J) = 2 * ∑ q ∈ F, mass G x q * k q ^ 2 := by
    rw [D2_congr G x (Ψ := fun I J => ∑ q ∈ F, ∑ r ∈ F, k q * k r * (sgn G q I J * sgn G r I J))
      (fun I J => by
        simp only [g, sum_mul_sum]
        exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring), D2_sum, mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [D2_sum, sum_congr rfl (fun r hr => by rw [D2_const_mul, h4 q hq r hr])]
    simp only [mul_ite, mul_zero, sum_ite_eq, hq, ite_true]
    ring
  have hdd : D2 G x (fun I J => (f I - f J) ^ 2) =
      2 * (Z G x * S G x (fun _ => True) (fun I => f I ^ 2) -
        S G x (fun _ => True) f ^ 2) := by
    rw [D2_congr G x (Ψ := fun I J => (f I ^ 2 * 1 + 1 * f J ^ 2) - 2 * (f I * f J))
      (fun I J => by ring), D2_sub, D2_add, D2_const_mul G x (fun I J => f I * f J),
      D2_prod G x (fun I => f I ^ 2) (fun _ => 1), D2_prod G x (fun _ => 1) (fun I => f I ^ 2),
      D2_prod G x f f, ← Z]
    ring
  have hex : D2 G x (fun I J => ((f I - f J) - g I J) ^ 2) =
      D2 G x (fun I J => (f I - f J) ^ 2) - 2 * D2 G x (fun I J => g I J * (f I - f J)) +
        D2 G x (fun I J => g I J * g I J) := by
    rw [← D2_const_mul, ← D2_sub, ← D2_add]
    exact D2_congr G x fun I J => by ring
  rw [hex, hdd, hcross, hsq] at h0
  change ∑ q ∈ F, mass G x q * k q ^ 2 ≤ Z G x * S G x (fun _ => True) (fun I => f I ^ 2) -
    S G x (fun _ => True) f ^ 2
  linarith

end DaviesKangOccupancy
