import Scores.Switch

/-!
# Local weights of stars

Partition of the hard-core law by the trace on a neighborhood, and the local quantities in the
corrected denominator.
-/

open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]

/-- open neighborhood. -/
def nO (G : SimpleGraph V) (i : V) : Finset V := (nb G i).erase i

theorem mem_nO {G : SimpleGraph V} {i j : V} : j ∈ nO G i ↔ G.Adj i j := by
  rw [nO, mem_erase, mem_nb]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact (h h').elim
    · exact h'
  · intro h; exact ⟨h.ne', Or.inr h⟩

/-- independent subsets. -/
def fam (G : SimpleGraph V) (A : Finset V) : Finset (Finset V) := A.powerset.filter (Indep G)

theorem mem_fam {G : SimpleGraph V} {A T : Finset V} : T ∈ fam G A ↔ T ⊆ A ∧ Indep G T := by
  simp [fam]

/-- total weight of the independent sets of at least two neighbors of `i`. -/
def Rw (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  ∑ T ∈ (fam G (nO G i)).filter (fun T => 2 ≤ T.card), wt x T

/-- total weight of the independent sets of neighbors of `i` outside `N[j]`. -/
def Ww (G : SimpleGraph V) (x : V → ℝ) (i j : V) : ℝ := ∑ T ∈ fam G (nO G i \ nb G j), wt x T

/-- unnormalized weight of the event that `N[i]` and `N[j]` are both vacant. -/
def be (G : SimpleGraph V) (x : V → ℝ) (i j : V) : ℝ := av G x (nb G i ∪ nb G j)

theorem be_comm (G : SimpleGraph V) (x : V → ℝ) (i j : V) : be G x i j = be G x j i := by
  rw [be, be, union_comm]

section
variable (G : SimpleGraph V) {x : V → ℝ}

theorem av_nb (x : V → ℝ) (i : V) : av G x (nb G i) = Zv G x i := rfl

theorem star_of_fam {i : V} {T : Finset V} (h : T ∈ fam G (nO G i)) : Star G (i, T) := by
  obtain ⟨h1, h2⟩ := mem_fam.1 h
  exact ⟨fun j hj => mem_nO.1 (h1 hj), h2⟩

theorem nbs_body (i : V) (T : Finset V) : nbs G (body (i, T)) = nb G i ∪ nbs G T := by
  simp [nbs, body, biUnion_insert]

theorem nbs_single (j : V) : nbs G {j} = nb G j := by simp [nbs]

theorem nbs_empty : nbs G ∅ = ∅ := by simp [nbs]

theorem one_le_av (hx : ∀ v, 0 ≤ x v) (A : Finset V) : 1 ≤ av G x A :=
  S_one_ge hx (disjoint_empty_left _)

theorem av_anti (hx : ∀ v, 0 ≤ x v) {A B : Finset V} (h : A ⊆ B) : av G x B ≤ av G x A :=
  S_le_of_imp hx (fun _ _ hI => hI.mono_right h) (fun _ _ _ => zero_le_one)

theorem be_le_left (hx : ∀ v, 0 ≤ x v) (i j : V) : be G x i j ≤ Zv G x i :=
  av_anti G hx subset_union_left

theorem be_le_right (hx : ∀ v, 0 ≤ x v) (i j : V) : be G x i j ≤ Zv G x j :=
  av_anti G hx subset_union_right

/-- partition by the trace on `A`. -/
theorem S_partition (x : V → ℝ) (P : Finset V → Prop) (f : Finset V → ℝ) (A : Finset V) :
    S G x P f = ∑ U ∈ A.powerset, S G x (fun I => P I ∧ I ∩ A = U) f := by
  simp only [S_def]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [sum_eq_single (I ∩ A)]
  · simp
  · intro U _ hU
    rw [ite_eq_right]
    rintro ⟨_, _, h⟩
    exact hU h.symm
  · intro h
    exact (h (mem_powerset.2 inter_subset_right)).elim

theorem trace_iff {i : V} {T I : Finset V} (hT : T ⊆ nO G i) (hI : Indep G I) :
    I ∩ nb G i = T ↔ I ∩ nbs G (body (i, T)) = T := by
  rw [nbs_body]
  constructor
  · intro h
    rw [inter_union_distrib_left, h, union_eq_left]
    intro a ha
    obtain ⟨haI, ha⟩ := mem_inter.1 ha
    obtain ⟨t, ht, hat⟩ := mem_nbs.1 ha
    have htI : t ∈ I := by rw [← h] at ht; exact (mem_inter.1 ht).1
    rcases mem_nb.1 hat with h' | h'
    · rwa [h']
    · exact (hI t htI a haI h').elim
  · intro h
    apply Subset.antisymm
    · intro a ha
      rw [← h]
      exact mem_inter.2 ⟨(mem_inter.1 ha).1, mem_union_left _ (mem_inter.1 ha).2⟩
    · intro a ha
      have := ha
      rw [← h] at this
      exact mem_inter.2 ⟨(mem_inter.1 this).1, mem_of_mem_erase (hT ha)⟩

/-- the law of the trace on `N[i]`. -/
theorem S_trace_nb (x : V → ℝ) {i : V} {T : Finset V} (h : T ∈ fam G (nO G i))
    (f : Finset V → ℝ) :
    S G x (fun I => I ∩ nb G i = T) f =
      wt x T * S G x (fun J => Disjoint J (nbs G (body (i, T)))) (fun J => f (J ∪ T)) := by
  obtain ⟨h1, h2⟩ := mem_fam.1 h
  rw [S_congr (Q := fun I => I ∩ nbs G (body (i, T)) = T) (g := f)
    (fun I hI => trace_iff G h1 hI) (fun _ _ _ => rfl)]
  exact S_trace G x h2 (nbs_mono G (subset_insert _ _)) f

theorem trace_mass (x : V → ℝ) {i : V} {T : Finset V} (h : T ∈ fam G (nO G i)) :
    S G x (fun I => I ∩ nb G i = T) (fun _ => 1) = wt x T * av G x (nbs G (body (i, T))) :=
  S_trace_nb G x h _

theorem inter_nO_iff {i : V} {T I : Finset V} (hT : T ⊆ nO G i) (hi : i ∉ I) :
    I ∩ nO G i = T ↔ I ∩ nb G i = T := by
  have : I ∩ nO G i = I ∩ nb G i := by
    ext a
    simp only [mem_inter, nO, mem_erase]
    constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => hi (h ▸ h1), h2⟩
  rw [this]

theorem not_mem_of_trace {i : V} {T I : Finset V} (hT : T ⊆ nO G i) (h : I ∩ nb G i = T) :
    i ∉ I := fun hi =>
  notMem_erase i (nb G i) (hT (h ▸ mem_inter.2 ⟨hi, self_mem_nb G i⟩))

/-- sums over the trace only see independent traces. -/
theorem sum_fam (x : V → ℝ) (P : Finset V → Prop) (f : Finset V → ℝ) (A : Finset V) :
    S G x P f = ∑ U ∈ fam G A, S G x (fun I => P I ∧ I ∩ A = U) f := by
  rw [S_partition G x P f A, fam, sum_filter]
  apply sum_congr rfl
  intro U _
  split_ifs with h
  · rfl
  · refine S_false fun I hI hh => h ?_
    rw [← hh.2]
    exact fun a ha b hb => hI a (mem_inter.1 ha).1 b (mem_inter.1 hb).1

/-- **Total mass.** -/
theorem Z_partition (x : V → ℝ) (i : V) :
    Z G x = x i * Zv G x i + ∑ T ∈ fam G (nO G i), wt x T * av G x (nbs G (body (i, T))) := by
  rw [Z, S_split G x _ _ (fun I => i ∈ I)]
  simp only [true_and]
  rw [S_mem, add_comm, sum_fam G x (fun I => i ∉ I) _ (nO G i)]
  congr 1
  apply sum_congr rfl
  intro T hT
  rw [← trace_mass G x hT]
  have h1 := (mem_fam.1 hT).1
  exact S_congr (fun I _ => ⟨fun h => (inter_nO_iff G h1 h.1).1 h.2, fun h =>
    ⟨not_mem_of_trace G h1 h, (inter_nO_iff G h1 (not_mem_of_trace G h1 h)).2 h⟩⟩)
    (fun _ _ _ => rfl)

/-- **Leaf mass.** -/
theorem leaf_partition (x : V → ℝ) {i j : V} (hij : G.Adj i j) :
    x j * Zv G x j = ∑ T ∈ (fam G (nO G i)).filter (fun T => j ∈ T),
      wt x T * av G x (nbs G (body (i, T))) := by
  rw [← S_mem, sum_fam G x (fun I => j ∈ I) _ (nO G i), sum_filter]
  apply sum_congr rfl
  intro T hT
  have h1 := (mem_fam.1 hT).1
  split_ifs with hj
  · rw [← trace_mass G x hT]
    refine S_congr (fun I hI => ⟨fun h => ?_, fun h => ?_⟩) (fun _ _ _ => rfl)
    · exact (inter_nO_iff G h1 (fun hi => hI i hi j h.1 hij)).1 h.2
    · refine ⟨?_, (inter_nO_iff G h1 (not_mem_of_trace G h1 h)).2 h⟩
      rw [← h] at hj; exact (mem_inter.1 hj).1
  · refine S_false fun I _ h => hj ?_
    rw [← h.2]
    exact mem_inter.2 ⟨h.1, mem_nO.2 hij⟩

/-- removing the selected neighbors of `i`. -/
theorem Zv_le_Ww (hx : ∀ v, 0 ≤ x v) {i j : V} (hij : G.Adj i j) :
    Zv G x j ≤ Ww G x i j * be G x i j := by
  rw [Zv, sum_fam G x _ _ (nO G i), Ww, sum_mul]
  have hsub : fam G (nO G i \ nb G j) ⊆ fam G (nO G i) := fun T hT =>
    mem_fam.2 ⟨(mem_fam.1 hT).1.trans sdiff_subset, (mem_fam.1 hT).2⟩
  rw [← sum_subset hsub]
  · apply sum_le_sum
    intro T hT
    have hT' := hsub hT
    have h1 := (mem_fam.1 hT').1
    have e : S G x (fun I => Disjoint I (nb G j) ∧ I ∩ nO G i = T) (fun _ => 1) =
        S G x (fun I => I ∩ nb G i = T) (fun I => if Disjoint I (nb G j) then 1 else 0) := by
      rw [S_ite_and]
      refine S_congr (fun I _ => ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩) (fun _ _ _ => rfl)
      · refine (inter_nO_iff G h1 (fun hi => ?_)).1 h.2
        exact disjoint_left.1 h.1 hi (mem_nb.2 (Or.inr hij.symm))
      · exact (inter_nO_iff G h1 (not_mem_of_trace G h1 h.1)).2 h.1
    rw [e, S_trace_nb G x hT', S_ite_and]
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg hx T)
    refine S_le_of_imp hx (fun J _ h => ?_) (fun _ _ _ => zero_le_one)
    rw [disjoint_union_right]
    refine ⟨h.1.mono_right ?_, h.2.mono_left subset_union_left⟩
    rw [nbs_body]; exact subset_union_left
  · intro T hT hT'
    refine S_false fun I _ h => hT' ?_
    refine mem_fam.2 ⟨fun a ha => mem_sdiff.2 ⟨(mem_fam.1 hT).1 ha, fun hb => ?_⟩,
      (mem_fam.1 hT).2⟩
    rw [← h.2] at ha
    exact disjoint_left.1 h.1 (mem_inter.1 ha).1 hb

/-- a vertex seen by `j` and not by `i` separates the two vacancies. -/
theorem be_lt (hx : ∀ v, 0 ≤ x v) {i j t : V} (ht : 0 < x t) (hj : t ∈ nb G j)
    (hi : t ∉ nb G i) : be G x i j < Zv G x i := by
  have h := S_split G x (fun J => Disjoint J (nb G i)) (fun _ => 1) (fun I => t ∈ I)
  have h1 : be G x i j ≤ S G x (fun I => Disjoint I (nb G i) ∧ t ∉ I) (fun _ => 1) :=
    S_le_of_imp hx (fun I _ hI => ⟨hI.mono_right subset_union_left, fun h =>
      disjoint_left.1 hI h (mem_union_right _ hj)⟩) (fun _ _ _ => zero_le_one)
  have h2 : 0 < S G x (fun I => Disjoint I (nb G i) ∧ t ∈ I) (fun _ => 1) := by
    rw [S_insert]
    exact mul_pos ht (lt_of_lt_of_le one_pos (S_one_ge hx ⟨disjoint_empty_left _, by simpa using hi⟩))
  rw [Zv, h]
  linarith

theorem Ww_ge_one (hx : ∀ v, 0 ≤ x v) (i j : V) : 1 ≤ Ww G x i j := by
  have hm : (∅ : Finset V) ∈ fam G (nO G i \ nb G j) :=
    mem_fam.2 ⟨empty_subset _, indep_empty G⟩
  have := single_le_sum (f := fun T => wt x T) (fun T _ => wt_nonneg hx T) hm
  simpa [Ww, wt] using this

theorem Rw_nonneg (hx : ∀ v, 0 ≤ x v) (i : V) : 0 ≤ Rw G x i :=
  sum_nonneg fun T _ => wt_nonneg hx T

/-- sums over traces split by size. -/
theorem fam_split (i : V) (φ : Finset V → ℝ) :
    ∑ T ∈ fam G (nO G i), φ T = φ ∅ + ∑ j ∈ nO G i, φ {j} +
      ∑ T ∈ (fam G (nO G i)).filter (fun T => 2 ≤ T.card), φ T := by
  rw [← sum_filter_add_sum_filter_not (fam G (nO G i)) (fun T => 2 ≤ T.card), add_comm]
  congr 1
  have : (fam G (nO G i)).filter (fun T => ¬ 2 ≤ T.card) =
      insert ∅ ((nO G i).image (fun j => ({j} : Finset V))) := by
    ext T
    simp only [mem_filter, mem_fam, mem_insert, mem_image]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      have : T.card = 0 ∨ T.card = 1 := by omega
      rcases this with h | h
      · exact Or.inl (card_eq_zero.1 h)
      · obtain ⟨j, rfl⟩ := card_eq_one.1 h
        exact Or.inr ⟨j, h1 (mem_singleton_self j), rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨⟨empty_subset _, indep_empty G⟩, by simp⟩
      · exact ⟨⟨singleton_subset_iff.2 hj, indep_single G j⟩, by simp⟩
  rw [this, sum_insert (by simp), sum_image (by intro a _ b _ h; simpa using h)]

/-- mass of the stars at `i` with at least two leaves. -/
theorem star_mass (x : V → ℝ) (i : V) :
    Z G x = (1 + x i) * Zv G x i + ∑ j ∈ nO G i, x j * be G x i j +
      ∑ T ∈ (fam G (nO G i)).filter (fun T => 2 ≤ T.card),
        wt x T * av G x (nbs G (body (i, T))) := by
  rw [Z_partition G x i, fam_split G i]
  simp only [nbs_body, nbs_empty, nbs_single, union_empty, wt, prod_empty, prod_singleton, av_nb, be]
  ring

theorem star_leaf (x : V → ℝ) {i j : V} (hij : G.Adj i j) :
    ∑ T ∈ (fam G (nO G i)).filter (fun T => 2 ≤ T.card),
      (if j ∈ T then wt x T * av G x (nbs G (body (i, T))) else 0) =
      x j * (Zv G x j - be G x i j) := by
  have h := leaf_partition G x hij
  rw [sum_filter, fam_split G i] at h
  have hs : ∑ k ∈ nO G i, (if j ∈ ({k} : Finset V) then
      wt x {k} * av G x (nbs G (body (i, {k}))) else 0) = x j * be G x i j := by
    simp only [mem_singleton, sum_ite_eq, mem_nO.2 hij, ite_true, nbs_body, nbs_single, be]
    simp [wt]
  rw [hs] at h
  simp only [notMem_empty, ite_false, zero_add] at h
  linarith
end

end DaviesKangOccupancy
