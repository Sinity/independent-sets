import FixedSize.Peel
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Independent sets of a fixed size: the main theorem

`numIndep G k` is the number of independent sets with `k` vertices. `Divisible G` says that for each
`i` the number of vertices of degree `i` is divisible by `i + 1`. `benchmark G` is then the
independence polynomial of the disjoint union of complete graphs with the same degrees.
-/

open Finset DaviesKangOccupancy Polynomial
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The number of vertices whose degree is `i - 1`. -/
def degCount (i : ℕ) : ℕ := (univ.filter fun v => G.degree v + 1 = i).card

/-- For every `i`, the number of vertices of degree `i - 1` is a multiple of `i`. -/
def Divisible : Prop := ∀ i, i ∣ degCount G i

/-- The number of independent sets with `k` vertices. -/
def numIndep (k : ℕ) : ℕ :=
  (univ.filter fun I : Finset V => G.IsIndepSet (I : Set V) ∧ I.card = k).card

/-- The generating polynomial `∏ (1 + i X) ^ (degCount i / i)` of the disjoint union of complete
graphs that has the same degrees. -/
def benchmark : ℕ[X] := ∏ i ∈ range (Fintype.card V + 1), (1 + C i * X) ^ (degCount G i / i)

/-- The number of vertices in components that are not complete. -/
def noncompletePart : ℕ :=
  (univ.filter fun v => ¬ G.IsClique (G.connectedComponentMk v).supp).card

variable {G}

theorem cd_degree (v : V) : cd G v = G.degree v + 1 := by
  rw [cd_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  ext u; simp [nbo]

theorem degCount_eq (i : ℕ) : degCount G i = (univ.filter fun v => cd G v = i).card := by
  simp only [degCount, cd_degree]

theorem numIndep_eq (k : ℕ) : numIndep G k = indCount G k := by
  rw [numIndep, indCount, ind]
  congr 1
  ext I; simp [indep_iff_isIndepSet]

/-- The benchmark over the reals, for counts `c`. -/
def benchR (N : ℕ) (c : ℕ → ℕ) : ℝ[X] := ∏ i ∈ range N, lin (i : ℝ) ^ (c i / i)

theorem benchmark_coeff (k : ℕ) :
    ((benchmark G).coeff k : ℝ) = (benchR (Fintype.card V + 1) (degCount G)).coeff k := by
  have : (benchmark G).map (Nat.castRingHom ℝ) = benchR (Fintype.card V + 1) (degCount G) := by
    simp [benchmark, benchR, lin, Polynomial.map_prod]
  rw [← this, coeff_map]; rfl

theorem degCount_zero {i : ℕ} (hi : Fintype.card V < i) : degCount G i = 0 := by
  rw [degCount_eq]
  refine card_eq_zero.2 (filter_false_of_mem fun v _ h => ?_)
  have : cd G v ≤ Fintype.card V := card_le_univ _
  omega

theorem benchR_extend {N M : ℕ} (h : N ≤ M) {c : ℕ → ℕ} (hc : ∀ i, N ≤ i → c i = 0) :
    benchR M c = benchR N c := by
  symm
  refine prod_subset (range_mono h) fun i _ hi => ?_
  rw [hc i (by simpa using hi), Nat.zero_div, pow_zero]

/-- A divisible graph matches an explicit family of sizes. -/
theorem Divisible.matches (h : Divisible G) : ∃ (ι : Type) (_ : Fintype ι) (s : ι → ℕ),
    Matches G s ∧ genB s = benchR (Fintype.card V + 1) (degCount G) := by
  let ι := Σ i : Fin (Fintype.card V + 1), Fin (degCount G i / i)
  let s : ι → ℕ := fun j => j.1
  refine ⟨ι, inferInstance, s, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, j⟩
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h0' : (i : ℕ) = 0 := h0
    have e : degCount G i / (i : ℕ) = 0 := by rw [h0', Nat.div_zero]
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq j.2 e)
  · intro i
    rw [← degCount_eq]
    have e : (univ.filter fun j => s j = i).card =
        ∑ a : Fin (Fintype.card V + 1), if (a : ℕ) = i then degCount G a / a else 0 := by
      rw [card_filter, Fintype.sum_sigma]
      refine sum_congr rfl fun a _ => ?_
      simp only [s]
      split_ifs <;> simp
    rw [e]
    by_cases hi : i < Fintype.card V + 1
    · rw [sum_eq_single_of_mem ⟨i, hi⟩ (mem_univ _) fun b _ hb =>
        ite_eq_right fun h => hb (Fin.ext h)]
      rw [ite_eq_left rfl]
      exact (Nat.mul_div_cancel' (h i)).symm
    · rw [sum_eq_zero fun a _ => ite_eq_right fun e => hi (lt_of_eq_of_lt e.symm a.2), mul_zero]
      exact degCount_zero (by omega)
  · rw [genB, benchR, Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range
      (fun i => lin (i : ℝ) ^ (degCount G i / i))]
    exact prod_congr rfl fun i _ => by simp [s]

/-- Everything needed to multiply by further factors. -/
structure Good (A B : ℝ[X]) : Prop where
  cmp : Cmp A B
  nnA : NN A
  nnB : NN B
  init : Init B

theorem Good.lin_mul {A B : ℝ[X]} (h : Good A B) (s : ℕ) :
    Good (lin (s : ℝ) * A) (lin (s : ℝ) * B) :=
  ⟨h.cmp.lin_mul h.nnA h.nnB h.init (Nat.cast_nonneg _), h.nnA.lin_mul (Nat.cast_nonneg _),
    h.nnB.lin_mul (Nat.cast_nonneg _), h.init.lin_mul h.nnB (Nat.cast_nonneg _)⟩

theorem Good.multiset {A B : ℝ[X]} (h : Good A B) (L : Multiset ℕ) :
    Good ((L.map fun i : ℕ => lin (i : ℝ)).prod * A) ((L.map fun i : ℕ => lin (i : ℝ)).prod * B) := by
  induction L using Multiset.induction_on with
  | empty => simpa using h
  | cons a L ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc, mul_assoc]
    exact ih.lin_mul a

theorem genA_nn : NN (genA G) := fun k => by rw [genA_coeff]; exact Nat.cast_nonneg _

theorem genB_nn {ι : Type*} [Fintype ι] (s : ι → ℕ) : NN (genB s) := fun k => by
  rw [genB_coeff]; exact esym_nonneg (fun _ _ => Nat.cast_nonneg _) k

theorem Matches.genB_init {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s) :
    Init (genB s) := by
  intro k hk
  rw [genB_coeff] at hk ⊢
  refine esym_eq_zero ?_
  by_contra hn
  have := h.bk_pos (k := k) (by rw [card_univ] at hn; omega)
  exact this.ne' hk

theorem lin_pow_nn (r : ℕ) (s : ℕ) {A : ℝ[X]} (h : NN A) : NN (lin (s : ℝ) ^ r * A) := by
  induction r with
  | zero => simpa using h
  | succ r ih => rw [pow_succ', mul_assoc]; exact ih.lin_mul (Nat.cast_nonneg _)

theorem lin_pow_init (r : ℕ) (s : ℕ) {A : ℝ[X]} (h : NN A) (h' : Init A) :
    Init (lin (s : ℝ) ^ r * A) := by
  induction r with
  | zero => simpa using h'
  | succ r ih =>
    rw [pow_succ', mul_assoc]; exact ih.lin_mul (lin_pow_nn r s h) (Nat.cast_nonneg _)

/-- Structure of a divisible graph. -/
theorem Divisible.split (h : Divisible G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (L : Multiset ℕ), NoComplete H ∧
      Divisible H ∧ (∀ i ∈ L, 0 < i ∧ ∃ v, cd G v = i) ∧ (∀ w, ∃ v, OnPath G v ∧ cd G v = cd H w) ∧
      Fintype.card V = Fintype.card W + L.sum ∧ Fintype.card W = noncompletePart G ∧
      genA G = (L.map fun i : ℕ => lin (i : ℝ)).prod * genA H ∧
      benchR (Fintype.card V + 1) (degCount G) =
        (L.map fun i : ℕ => lin (i : ℝ)).prod * benchR (Fintype.card W + 1) (degCount H) := by
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7⟩ := peel _ V G rfl
  have hc (i : ℕ) : degCount G i = degCount H i + i * L.count i := by
    rw [degCount_eq, degCount_eq]; exact h6 i
  refine ⟨W, iW, H, L, h1, fun i => ?_, h2, h3, h4, ?_, h7, ?_⟩
  · have := h i
    rw [hc] at this
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).1 this
  · rw [h5, noncompletePart]
    congr 1
    ext v; simp [onPath_iff]
  · rw [← benchR_extend (N := Fintype.card W + 1) (M := Fintype.card V + 1) (by omega)
      (fun i hi => degCount_zero (by omega))]
    rw [prod_multiset_map_count]
    have hsub : L.toFinset ⊆ range (Fintype.card V + 1) := by
      intro i hi
      obtain ⟨_, v, hv⟩ := h2 i (Multiset.mem_toFinset.1 hi)
      have : cd G v ≤ Fintype.card V := card_le_univ _
      exact mem_range.2 (by omega)
    rw [prod_subset hsub fun i _ hi => by
      rw [Multiset.count_eq_zero.2 fun h => hi (Multiset.mem_toFinset.2 h), pow_zero]]
    rw [benchR, benchR, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_add, hc]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : L.count 0 = 0 := Multiset.count_eq_zero.2 fun h => lt_irrefl _ (h2 0 h).1
      simp [this]
    · rw [Nat.add_mul_div_left _ _ hi, Nat.add_comm]

theorem Good.final (h : Good (genA G) (benchR (Fintype.card V + 1) (degCount G))) (k : ℕ) :
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  have := h.cmp k
  rw [genA_coeff, genA_coeff, ← benchmark_coeff, ← benchmark_coeff] at this
  rw [numIndep_eq, numIndep_eq]
  exact_mod_cast this

/-- **Explicit form.** Let `G` be divisible with maximum degree at most eight, and let its components
that are not complete have at least `5 * 10 ^ 9` vertices together. Then the comparison holds for
every size. -/
theorem fixed_size_of_large_noncomplete (h : Divisible G) (hD : ∀ v, G.degree v ≤ 8)
    (hN : 5 * 10 ^ 9 ≤ noncompletePart G) (k : ℕ) :
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.split
  refine Good.final ?_ k
  rw [h7, h8]
  obtain ⟨ι, _, s, hs, e⟩ := h2.matches
  rw [← e]
  refine Good.multiset ⟨fun k => ?_, genA_nn, genB_nn s, hs.genB_init⟩ L
  rw [genA_coeff, genA_coeff, genB_coeff, genB_coeff]
  refine hs.noncomplete h1 (fun w => ?_) (by rw [h6]; exact hN) k
  obtain ⟨v, _, hv⟩ := h4 w
  rw [← hv, cd_degree]
  exact Nat.succ_le_succ (hD v)

/-- **Small sizes.** Without any bound on the order or the degrees, the comparison holds for
`4 (k - 1) (Δ + 1) ≤ n`, where `Δ` is at least the maximum degree. -/
theorem fixed_size_of_small_rank (h : Divisible G) {Δ : ℕ} (hD : ∀ v, G.degree v ≤ Δ) (k : ℕ)
    (hk : 4 * (k - 1) * (Δ + 1) ≤ Fintype.card V) :
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  obtain ⟨ι, _, s, hs, e⟩ := h.matches
  have := hs.low_rank (D := Δ + 1) (fun v => by rw [cd_degree]; exact Nat.succ_le_succ (hD v)) hk
  rw [← genB_coeff, ← genB_coeff, e, ← benchmark_coeff, ← benchmark_coeff] at this
  rw [numIndep_eq, numIndep_eq]
  exact_mod_cast this

/-! ### Small noncomplete parts -/

section transport

variable {W W' : Type*} [Fintype W] [Fintype W'] {H : SimpleGraph W} {H' : SimpleGraph W'}
  (f : H ≃g H')
include f

theorem indCount_iso (k : ℕ) : indCount H k = indCount H' k := by
  refine card_bij (fun I _ => I.map f.toEquiv.toEmbedding) ?_ (fun I _ J _ h => map_injective _ h) ?_
  · intro I hI
    obtain ⟨h1, h2⟩ := mem_ind.1 hI
    refine mem_ind.2 ⟨?_, by rw [card_map, h2]⟩
    intro a ha b hb
    obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
    exact fun e => h1 a ha' b hb' (f.map_adj_iff.1 e)
  · intro J hJ
    obtain ⟨h1, h2⟩ := mem_ind.1 hJ
    refine ⟨J.map f.symm.toEquiv.toEmbedding, mem_ind.2 ⟨?_, by rw [card_map, h2]⟩, ?_⟩
    · intro a ha b hb
      obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
      exact fun e => h1 a ha' b hb' (f.symm.map_adj_iff.1 e)
    · rw [map_map]
      convert map_refl
      ext a; simp

theorem genA_iso : genA H = genA H' := by
  ext k; rw [genA_coeff, genA_coeff, indCount_iso f]

theorem degCount_iso (i : ℕ) : degCount H i = degCount H' i := by
  refine card_bij (fun v _ => f v) ?_ (fun v _ w _ h => f.injective h) ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [← hv, f.degree_eq]
  · intro w hw
    refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rw [← hw, f.symm.degree_eq]

theorem noComplete_iso (h : NoComplete H) : NoComplete H' := by
  intro v
  obtain ⟨x, u, y, h1, h2, h3, h4, h5⟩ := h (f.symm v)
  refine ⟨f x, f u, f y, fun e => h1 (f.injective e), f.map_adj_iff.2 h2, f.map_adj_iff.2 h3,
    fun e => h4 (f.map_adj_iff.1 e), ?_⟩
  rcases h5 with h | h | h <;> rw [← h, f.apply_symm_apply] <;> simp

end transport

/-- For one graph without complete components, enough copies of one complete graph suffice. -/
theorem core_threshold {n : ℕ} (H : SimpleGraph (Fin n)) (s₀ : ℕ) : ∃ R, ∀ r ≥ R, NoComplete H →
    Divisible H → 0 < s₀ → Good (lin (s₀ : ℝ) ^ r * genA H)
      (lin (s₀ : ℝ) ^ r * benchR (Fintype.card (Fin n) + 1) (degCount H)) := by
  by_cases hh : NoComplete H ∧ Divisible H ∧ 0 < s₀
  swap
  · exact ⟨0, fun r _ a b c => absurd ⟨a, b, c⟩ hh⟩
  obtain ⟨nc, hd, hs₀⟩ := hh
  obtain ⟨ι, _, s, hs, e⟩ := hd.matches
  have rest (r : ℕ) (hc : Cmp (lin (s₀ : ℝ) ^ r * genA H) (lin (s₀ : ℝ) ^ r * genB s)) :
      Good (lin (s₀ : ℝ) ^ r * genA H) (lin (s₀ : ℝ) ^ r * genB s) :=
    ⟨hc, lin_pow_nn r s₀ genA_nn, lin_pow_nn r s₀ (genB_nn s),
      lin_pow_init r s₀ (genB_nn s) hs.genB_init⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have eA : genA H = genB s := by
      ext k
      rw [genA_coeff, genB_coeff]
      have hι : Fintype.card ι = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun j => ?_⟩
        have h1 : 0 < s j * (univ.filter fun i => s i = s j).card :=
          Nat.mul_pos (hs.pos j) (card_pos.2 ⟨j, by simp⟩)
        rw [← hs.count] at h1
        obtain ⟨v, _⟩ := card_pos.1 h1
        exact v.elim0
      rcases k with _ | k
      · rw [indCount_zero]; simp [bk]
      · rw [indCount_eq_zero (by simp), bk, esym_eq_zero (by rw [card_univ, hι]; omega)]
        simp
    refine ⟨0, fun r _ _ _ _ => ?_⟩
    rw [← e]
    refine rest r fun k => ?_
    rw [eA, mul_comm]
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨R, hR⟩ := hs.pad nc (s₀ := s₀) (Nat.cast_pos.2 hs₀)
    refine ⟨R, fun r hr _ _ _ => ?_⟩
    rw [← e]
    exact rest r (hR r hr)

/-- One threshold for all graphs on fewer than `M` vertices. -/
theorem uniform_threshold (M : ℕ) : ∃ R, ∀ n < M, ∀ (H : SimpleGraph (Fin n)), ∀ s₀ : ℕ, s₀ < 10 →
    ∀ r ≥ R, NoComplete H → Divisible H → 0 < s₀ → Good (lin (s₀ : ℝ) ^ r * genA H)
      (lin (s₀ : ℝ) ^ r * benchR (Fintype.card (Fin n) + 1) (degCount H)) := by
  choose f hf using fun (q : (Σ n : Fin M, SimpleGraph (Fin n)) × Fin 10) =>
    core_threshold q.1.2 q.2
  obtain ⟨R, hR⟩ := (Set.finite_range f).bddAbove
  refine ⟨R, fun n hn H s₀ hs r hr => ?_⟩
  exact hf (⟨⟨n, hn⟩, H⟩, ⟨s₀, hs⟩) r ((hR ⟨_, rfl⟩).trans hr)

/-- A long list of numbers at most nine contains one of them often. -/
theorem exists_often (L : Multiset ℕ) (h : ∀ i ∈ L, i ≤ 9) (R : ℕ) (hL : 90 * R < L.sum) :
    ∃ i < 10, R ≤ L.count i ∧ i ∈ L := by
  by_contra hcon
  push Not at hcon
  have h1 : L.sum ≤ L.card * 9 := Multiset.sum_le_card_nsmul L 9 h
  have h2 : L.card = ∑ i ∈ range 10, L.count i :=
    (Multiset.sum_count_eq_card fun i hi => mem_range.2 (Nat.lt_succ_iff.2 (h i hi))).symm
  have h3 : ∑ i ∈ range 10, L.count i ≤ ∑ _i ∈ range 10, R := by
    refine sum_le_sum fun i hi => ?_
    by_cases hiL : i ∈ L
    · by_contra hlt
      exact hcon i (mem_range.1 hi) (by omega) hiL
    · rw [Multiset.count_eq_zero.2 hiL]; exact Nat.zero_le _
  rw [sum_const, card_range, smul_eq_mul] at h3
  omega

/-- **Main theorem.** For all sufficiently large divisible graphs with maximum degree at most eight
the comparison holds for every size. -/
theorem fixed_size : ∃ N : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Divisible G →
    (∀ v, G.degree v ≤ 8) → N ≤ Fintype.card V → ∀ k,
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 5 * 10 ^ 9 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := uniform_threshold M
  refine ⟨M + 90 * R + 1, fun V _ G h hD hN k => ?_⟩
  by_cases hbig : 5 * 10 ^ 9 ≤ noncompletePart G
  · exact fixed_size_of_large_noncomplete h hD hbig k
  rw [← hM] at hbig
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.split
  refine Good.final ?_ k
  have hL : ∀ i ∈ L, i ≤ 9 := by
    intro i hi
    obtain ⟨_, v, hv⟩ := h3 i hi
    rw [← hv, cd_degree]; exact Nat.succ_le_succ (hD v)
  obtain ⟨i, hi, hc, hiL⟩ := exists_often L hL R (by omega)
  -- transport the core to `Fin n`
  let f : H ≃g H.map (Fintype.equivFin W).toEmbedding := SimpleGraph.Iso.map (Fintype.equivFin W) H
  have g := hR (Fintype.card W) (by omega) (H.map (Fintype.equivFin W).toEmbedding) i hi
    (L.count i) hc (noComplete_iso f h1) (fun j => by rw [← degCount_iso f]; exact h2 j)
    (h3 i hiL).1
  have eb : benchR (Fintype.card (Fin (Fintype.card W)) + 1)
      (degCount (H.map (Fintype.equivFin W).toEmbedding)) =
      benchR (Fintype.card W + 1) (degCount H) := by
    rw [Fintype.card_fin, funext (degCount_iso f)]
  rw [← genA_iso f, eb] at g
  have sp : (L.map fun i : ℕ => lin (i : ℝ)).prod =
      ((L.filter fun j => j ≠ i).map fun i : ℕ => lin (i : ℝ)).prod * lin (i : ℝ) ^ L.count i := by
    conv_lhs => rw [← Multiset.filter_add_not (fun j => j ≠ i) L]
    rw [Multiset.map_add, Multiset.prod_add]
    congr 1
    have : L.filter (fun j => ¬ j ≠ i) = Multiset.replicate (L.count i) i := by
      simp only [not_not]; exact Multiset.filter_eq' L i
    rw [this, Multiset.map_replicate, Multiset.prod_replicate]
  rw [h7, h8, sp, mul_assoc, mul_assoc]
  exact g.multiset _

end FixedSize
