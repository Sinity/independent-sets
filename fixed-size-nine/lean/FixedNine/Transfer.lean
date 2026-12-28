import FixedNine.Thin

/-!
# Payments between independent sets of the same size

`cycle_transfer` generalizes `circuit_transfer` to weights that depend on the output. `charge` is the
counting step for all other exchanges, and `repl` the exchange itself.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Nine

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-! ### Counting -/

theorem charge {α β : Type*} (K : Finset α) (R : Finset β) (key : α → β) (maps : ∀ q ∈ K, key q ∈ R)
    (p : α → ℝ) (n : β → ℕ) (g : β → ℝ) (hg : ∀ r ∈ R, 0 ≤ g r) (hp : ∀ q ∈ K, p q ≤ g (key q))
    (hn : ∀ r ∈ R, ∀ Q ⊆ K, (∀ q ∈ Q, key q = r) → Q.card ≤ n r) :
    ∑ q ∈ K, p q ≤ ∑ r ∈ R, n r * g r := by
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun r hr => ?_
  calc ∑ q ∈ K with key q = r, p q ≤ ∑ q ∈ K with key q = r, g r :=
        sum_le_sum fun q hq => by
          obtain ⟨h1, h2⟩ := mem_filter.1 hq
          exact h2 ▸ hp q h1
    _ = ((K.filter (fun q => key q = r)).card : ℝ) * g r := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hn r hr _ (filter_subset _ _)
        fun q hq => (mem_filter.1 hq).2)) (hg r hr)

/-- Pairs in `S` that contain `a`. -/
theorem card_pairs {S : Finset V} {a : V} (ha : a ∈ S) :
    ((powersetCard 2 S).filter (fun T => a ∈ T)).card ≤ S.card - 1 := by
  have hc : ((powersetCard 2 S).filter (fun T => a ∈ T)).card ≤ (powersetCard 1 (S.erase a)).card := by
    apply card_le_card_of_injOn (fun T => T.erase a)
    · intro T hT
      obtain ⟨hT, haT⟩ := mem_filter.1 (mem_coe.1 hT)
      obtain ⟨hT, hc⟩ := mem_powersetCard.1 hT
      exact mem_coe.2 (mem_powersetCard.2 ⟨erase_subset_erase _ hT, by
        rw [card_erase_of_mem haT, hc]⟩)
    · intro T hT T' hT' h
      have h1 := (mem_filter.1 (mem_coe.1 hT)).2
      have h2 := (mem_filter.1 (mem_coe.1 hT')).2
      rw [← insert_erase h1, ← insert_erase h2]
      exact congrArg (insert a) h
  rwa [card_powersetCard, Nat.choose_one_right, card_erase_of_mem ha] at hc

/-! ### Exchanging a set -/

theorem sel_subI (I : Finset V) (z : V) : sel G I z ⊆ I := inter_subset_left

/-- Replace `U` by `W`. -/
def repl (I U W : Finset V) : Finset V := (I \ U) ∪ W

section repl

variable {k : ℕ} {I U W : Finset V} (hI : I ∈ ind G k) (hU : U ⊆ I) (hW : ∀ w ∈ W, w ∉ I)
  (hh : ∀ w ∈ W, sel G I w ⊆ U) (hf : ∀ v ∈ W, ∀ w ∈ W, ¬ G.Adj v w)
include hI hU hW hh hf

theorem repl_mem {m : ℕ} (hm : k + W.card = m + U.card) : repl I U W ∈ ind G m := by
  obtain ⟨hi, hk⟩ := mem_ind.1 hI
  have aux : ∀ a ∈ I \ U, ∀ w ∈ W, ¬ G.Adj w a := fun a ha w hw h =>
    (mem_sdiff.1 ha).2 (hh w hw (mem_sel.2 ⟨(mem_sdiff.1 ha).1, h⟩))
  refine mem_ind.2 ⟨?_, ?_⟩
  · intro a ha b hb
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hi a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1
    · exact fun h => aux a ha b hb h.symm
    · exact aux b hb a ha
    · exact hf a ha b hb
  · have hdis : Disjoint (I \ U) W := disjoint_left.2 fun a ha hc => hW a hc (mem_sdiff.1 ha).1
    rw [repl, card_union_of_disjoint hdis, card_sdiff_of_subset hU]
    have := card_le_card hU
    omega

omit hU hW hh hf in
theorem sel_repl {x : V} (hx : x ∈ I) : sel G (repl I U W) x = W.filter (G.Adj x) := by
  ext a
  simp only [mem_sel, repl, mem_union, mem_sdiff, mem_filter]
  constructor
  · rintro ⟨h | h, ha⟩
    · exact absurd ha ((mem_ind.1 hI).1 x hx a h.1)
    · exact ⟨h, ha⟩
  · rintro ⟨h, ha⟩
    exact ⟨Or.inr h, ha⟩

omit hI hh hf in
theorem repl_undo : repl (repl I U W) W U = I := by
  ext a
  simp only [repl, mem_union, mem_sdiff]
  have := @hU a
  have := hW a
  tauto

omit hI hU hW hh hf in
theorem repl_lost : I \ repl I U W ⊆ U := by
  intro a ha
  obtain ⟨ha, hn⟩ := mem_sdiff.1 ha
  by_contra h
  exact hn (mem_union_left _ (mem_sdiff.2 ⟨ha, h⟩))

end repl

/-! ### The common factor -/

/-- The amounts are divided by this function of the ratio at their source. -/
def Lz (c : ℝ) : ℝ := 1 + c / 2 + c ^ 2 / 30

def bb (G : SimpleGraph V) (k : ℕ) (I : Finset V) : ℝ := 1 / Lz (ratio G k I)

theorem Lz_pos {c : ℝ} (hc : 0 ≤ c) : 0 < Lz c := by unfold Lz; positivity

theorem bb_pos (k : ℕ) (I : Finset V) : 0 < bb G k I :=
  one_div_pos.2 (Lz_pos (ratio_nonneg k I))

theorem Lz_mono {c d : ℝ} (hc : 0 ≤ c) (h : c ≤ d) : Lz c ≤ Lz d := by unfold Lz; nlinarith

theorem Lz_mul {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) : Lz (c + d) ≤ Lz c * Lz d := by
  unfold Lz
  have := mul_nonneg hc hd
  have := mul_nonneg this hc
  have := mul_nonneg (mul_nonneg hc hd) hd
  have := mul_nonneg (mul_nonneg hc hd) (mul_nonneg hc hd)
  nlinarith

theorem ratio_lost (hD : ∀ v, cd G v ≤ 10) {k : ℕ} {I J : Finset V} {n : ℕ}
    (h : (I \ J).card ≤ n) : ratio G k J ≤ ratio G k I + 10 * n / k := by
  have h1 := card_le_card (avail_exchange (G := G) I J)
  have h2 := card_union_le (FreeVolume.avail G I) ((I \ J).biUnion (nb G))
  have h3 : ((I \ J).biUnion (nb G)).card ≤ (I \ J).card * 10 :=
    card_biUnion_le_card_mul _ _ _ fun v _ => hD v
  have h5 : (FreeVolume.avail G J).card ≤ (FreeVolume.avail G I).card + 10 * n := by omega
  unfold ratio
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h5) (Nat.cast_nonneg _)

theorem bb_le {k : ℕ} {I J : Finset V} {δ A : ℝ} (h : ratio G k J ≤ ratio G k I + δ) (hδ : 0 ≤ δ)
    (hA : Lz δ ≤ A) : bb G k I ≤ A * bb G k J := by
  have h1 := ratio_nonneg (G := G) k I
  have h2 := ratio_nonneg (G := G) k J
  have p1 := Lz_pos h1
  have p2 := Lz_pos h2
  unfold bb
  rw [mul_one_div, div_le_div_iff₀ p1 p2, one_mul]
  calc Lz (ratio G k J) ≤ Lz (ratio G k I + δ) := Lz_mono h2 h
    _ ≤ Lz (ratio G k I) * Lz δ := Lz_mul h1 hδ
    _ ≤ Lz (ratio G k I) * A := mul_le_mul_of_nonneg_left hA p1.le
    _ = _ := mul_comm _ _

/-- For exchanges of `n ≤ 3` vertices. -/
theorem bb_le_small (hD : ∀ v, cd G v ≤ 10) {k : ℕ} (hk : 100 ≤ k) {I J : Finset V} {n : ℕ}
    (h : (I \ J).card ≤ n) {A : ℝ} (hA : Lz (n / 10) ≤ A) : bb G k I ≤ A * bb G k J := by
  have hk' : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine bb_le ((ratio_lost hD h).trans (add_le_add le_rfl ?_)) (by positivity) hA
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- The share of one vertex in an exchange along a circuit. -/
theorem bb_share (hD : ∀ v, cd G v ≤ 10) {k : ℕ} (hk : 100 ≤ k) {I J : Finset V} {n : ℕ}
    (h : (I \ J).card ≤ n) (h2 : 2 ≤ n) (hn : n ≤ k) :
    bb G k I / n ≤ 551 / 1000 * bb G k J := by
  have hk' : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn' : (n : ℝ) ≤ k := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  rw [div_le_iff₀ hn0]
  have : bb G k I ≤ (551 / 1000 * n) * bb G k J := by
    refine bb_le (ratio_lost hD h) (by positivity) ?_
    unfold Lz
    have e1 : 10 * (n : ℝ) / k / 2 ≤ n / 20 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have e2 : (10 * (n : ℝ) / k) ^ 2 / 30 ≤ 1 / 3000 * n ^ 2 := by
      rw [div_pow, div_div, div_le_iff₀ (by positivity)]
      have : (10000 : ℝ) ≤ k ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (sq_nonneg (n : ℝ))
      nlinarith
    have e3 : (10 * (n : ℝ) / k) ^ 2 / 30 ≤ 10 / 3 := by
      have : 10 * (n : ℝ) / k ≤ 10 := by rw [div_le_iff₀ hk0]; linarith
      have p : 0 ≤ 10 * (n : ℝ) / k := by positivity
      nlinarith
    by_cases hc : (n : ℝ) ≤ 10
    · nlinarith
    · push Not at hc; nlinarith
  linarith

/-! ### Circuits -/

/-- Weight of a configuration in the output `J`. -/
def cwJ (G : SimpleGraph V) (J : Finset V) (p : Finset V × Finset V) : ℝ :=
  Real.sqrt (∏ z ∈ p.2, ∏ a ∈ p.1 ∩ nbo G z, (1 / dg (opts G J) z a : ℝ))

theorem cover_inter {I C : Finset V} {z : V} (hz : z ∈ C) :
    cover (sel G I) C ∩ nbo G z = sel G I z := by
  ext a
  simp only [mem_inter, sel]
  exact ⟨fun h => ⟨cover_sub I C h.1, h.2⟩, fun h =>
    ⟨mem_cover.2 ⟨z, hz, mem_inter.2 h⟩, h.2⟩⟩

theorem cwJ_eq (I C : Finset V) : cwJ G (exch G I C) (cover (sel G I) C, C) = cw G I C := by
  unfold cwJ cw
  congr 1
  exact prod_congr rfl fun z hz => by rw [cover_inter hz]

/-- Payments along conflict-free circuits with weights that depend on the output. -/
theorem cycle_transfer (k : ℕ) (L : Finset V → Finset V) (w : Finset V → V → ℝ)
    (W : Finset V → Finset V × Finset V → ℝ) (φ : Finset V → ℝ) (β : Finset V → V → ℝ)
    (hL : ∀ I ∈ ind G k, ∀ z ∈ L I, z ∉ I ∧ 2 ≤ (sel G I z).card)
    (hW0 : ∀ J p, 0 ≤ W J p)
    (hpay : ∀ I ∈ ind G k, ∑ z ∈ L I, w I z - (cover (sel G I) (L I)).card ≤
      ∑ C ∈ freeCircuits (sel G I) G.Adj (L I), W (exch G I C) (cover (sel G I) C, C))
    (hdec : ∀ J x, ∀ F : Finset (Finset V × Finset V), (∀ p ∈ F, ∃ I ∈ ind G k,
      ∃ C ∈ freeCircuits (sel G I) G.Adj (L I), exch G I C = J ∧ x ∈ cover (sel G I) C ∧
        p = (cover (sel G I) C, C)) → ∑ p ∈ F, W J p ≤ 1)
    (hφ : ∀ I, 0 ≤ φ I) (hβ : ∀ J x, 0 ≤ β J x)
    (hb : ∀ I ∈ ind G k, ∀ C ∈ freeCircuits (sel G I) G.Adj (L I), ∀ x ∈ cover (sel G I) C,
      φ I / C.card ≤ β (exch G I C) x) :
    ∑ I ∈ ind G k, φ I * (∑ z ∈ L I, w I z - (cover (sel G I) (L I)).card) ≤
      ∑ J ∈ ind G k, ∑ x, β J x := by
  set K : Finset (Σ _ : Finset V, Finset V) :=
    (ind G k).sigma (fun I => freeCircuits (sel G I) G.Adj (L I)) with hK
  let ω : (Σ _ : Finset V, Finset V) → ℝ := fun q =>
    W (exch G q.1 q.2) (cover (sel G q.1) q.2, q.2)
  have fact : ∀ q ∈ K, q.1 ∈ ind G k ∧ IsCircuit (sel G q.1) q.2 ∧ Free G.Adj q.2 ∧
      (∀ z ∈ q.2, z ∉ q.1) ∧ (∀ z ∈ q.2, 2 ≤ (sel G q.1 z).card) ∧ q.2 ⊆ L q.1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    obtain ⟨h3, h4, h5⟩ := mem_freeCircuits.1 h2
    exact ⟨h1, h4, h5, fun z hz => (hL _ h1 z (h3 hz)).1, fun z hz => (hL _ h1 z (h3 hz)).2, h3⟩
  calc ∑ I ∈ ind G k, φ I * (∑ z ∈ L I, w I z - (cover (sel G I) (L I)).card)
      ≤ ∑ I ∈ ind G k, φ I * ∑ C ∈ freeCircuits (sel G I) G.Adj (L I), ω ⟨I, C⟩ :=
        sum_le_sum fun I hI => mul_le_mul_of_nonneg_left (hpay I hI) (hφ I)
    _ = ∑ q ∈ K, φ q.1 * ω q := by
        rw [hK, sum_sigma]
        exact sum_congr rfl fun I _ => mul_sum _ _ _
    _ ≤ ∑ q ∈ K, ∑ x, if x ∈ cover (sel G q.1) q.2 then β (exch G q.1 q.2) x * ω q else 0 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fact q hq
        have hpos : (0 : ℝ) < q.2.card := Nat.cast_pos.2 (card_pos.2 h2.1)
        have hw : 0 ≤ ω q := hW0 _ _
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        calc φ q.1 * ω q
            = ∑ x ∈ cover (sel G q.1) q.2, φ q.1 / q.2.card * ω q := by
              rw [sum_const, h2.card_cover h5, nsmul_eq_mul]
              field_simp
          _ ≤ _ := sum_le_sum fun x hx => mul_le_mul_of_nonneg_right
              (hb q.1 h1 q.2 (mem_sigma.1 hq).2 x hx) hw
    _ = ∑ x, ∑ J ∈ ind G k, ∑ q ∈ K with exch G q.1 q.2 = J,
          if x ∈ cover (sel G q.1) q.2 then β (exch G q.1 q.2) x * ω q else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => (sum_fiberwise_of_maps_to (fun q hq => ?_) _).symm
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fact q hq
        exact exch_mem h1 h2 h3 h4 h5
    _ ≤ ∑ x, ∑ J ∈ ind G k, β J x := by
        refine sum_le_sum fun x _ => sum_le_sum fun J _ => ?_
        have e : (∑ q ∈ K with exch G q.1 q.2 = J, if x ∈ cover (sel G q.1) q.2 then
            β (exch G q.1 q.2) x * ω q else 0) =
            β J x * ∑ q ∈ K with (exch G q.1 q.2 = J ∧ x ∈ cover (sel G q.1) q.2),
              W J (cover (sel G q.1) q.2, q.2) := by
          rw [← filter_filter, sum_filter (p := fun q : (Σ _ : Finset V, Finset V) =>
            x ∈ cover (sel G q.1) q.2), mul_sum]
          refine sum_congr rfl fun q hq => ?_
          simp only [ω]
          rw [(mem_filter.1 hq).2]
          split_ifs <;> simp
        rw [e]
        refine mul_le_of_le_one_right (hβ J x) ?_
        set Q := K.filter (fun q => exch G q.1 q.2 = J ∧ x ∈ cover (sel G q.1) q.2) with hQ
        have inj : Set.InjOn (fun q : (Σ _ : Finset V, Finset V) =>
            (cover (sel G q.1) q.2, q.2)) Q := by
          intro q hq q' hq' heq
          obtain ⟨hq, hj, _⟩ := mem_filter.1 (mem_coe.1 hq)
          obtain ⟨hq', hj', _⟩ := mem_filter.1 (mem_coe.1 hq')
          have u := exch_undo (G := G) (fact q hq).2.2.2.1
          have u' := exch_undo (G := G) (fact q' hq').2.2.2.1
          simp only [Prod.mk.injEq] at heq
          have h1 : q.1 = q'.1 := by rw [← u, ← u', hj, hj', heq.1, heq.2]
          exact Sigma.ext h1 (heq_of_eq heq.2)
        have := hdec J x (Q.image (fun q => (cover (sel G q.1) q.2, q.2))) (by
            intro p hp
            obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
            obtain ⟨hq, hj, hx⟩ := mem_filter.1 hq
            obtain ⟨h1, h2⟩ := mem_sigma.1 hq
            exact ⟨q.1, h1, q.2, h2, hj, hx, rfl⟩)
        rwa [sum_image inj] at this
    _ = ∑ J ∈ ind G k, ∑ x, β J x := sum_comm

/-- How many of the levels below `N` lie below all prices at the hits of `z`. -/
def low (G : SimpleGraph V) (N : ℕ) (q : V → ℕ) (I : Finset V) (z : V) : ℕ :=
  ((range N).filter fun a => ∀ x ∈ sel G I z, a < q x).card

theorem card_lt_range {N m : ℕ} (h : m ≤ N) : ((range N).filter fun a => a < m).card = m := by
  have : (range N).filter (fun a => a < m) = range m := by
    ext a; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

/-- Sum over all price levels. -/
theorem layers (k N : ℕ) (P : Finset V → Finset V) (w : Finset V → V → ℝ) (q : Finset V → V → ℕ)
    (hq : ∀ I x, q I x ≤ N) (φ : Finset V → ℝ) (hφ : ∀ I, 0 ≤ φ I) (β : Finset V → V → ℝ)
    (B : Finset V → V → ℕ) (hB : ∀ J x, B J x ≤ N)
    (h : ∀ a, ∑ I ∈ ind G k, φ I *
      (∑ z ∈ (P I).filter (fun z => ∀ x ∈ sel G I z, a < q I x), w I z -
        (cover (sel G I) ((P I).filter (fun z => ∀ x ∈ sel G I z, a < q I x))).card) ≤
      ∑ J ∈ ind G k, ∑ x, if a < B J x then β J x else 0) :
    ∑ I ∈ ind G k, φ I * (∑ z ∈ P I, w I z * low G N (q I) I z - ∑ x ∈ I, (q I x : ℝ)) ≤
      ∑ J ∈ ind G k, ∑ x, B J x * β J x := by
  have tot := sum_le_sum fun a (_ : a ∈ range N) => h a
  have e2 : ∑ a ∈ range N, ∑ J ∈ ind G k, ∑ x, (if a < B J x then β J x else 0) =
      ∑ J ∈ ind G k, ∑ x, B J x * β J x := by
    rw [sum_comm]
    refine sum_congr rfl fun J _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, sum_const, card_lt_range (hB J x), nsmul_eq_mul]
  rw [e2, sum_comm] at tot
  refine le_trans (sum_le_sum fun I _ => ?_) tot
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hφ I)
  rw [sum_sub_distrib]
  apply sub_le_sub
  · apply le_of_eq
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  · calc ∑ a ∈ range N, ((cover (sel G I)
          ((P I).filter (fun z => ∀ x ∈ sel G I z, a < q I x))).card : ℝ)
        ≤ ∑ a ∈ range N, ((I.filter (fun x => a < q I x)).card : ℝ) := by
          refine sum_le_sum fun a _ => Nat.cast_le.2 (card_le_card fun x hx => ?_)
          obtain ⟨z, hz, hxz⟩ := mem_cover.1 hx
          exact mem_filter.2 ⟨(mem_sel.1 hxz).1, (mem_filter.1 hz).2 x hxz⟩
      _ = ∑ x ∈ I, (q I x : ℝ) := by
          simp_rw [card_filter, Nat.cast_sum]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [← Nat.cast_sum, ← card_filter, card_lt_range (hq I x)]

end FixedSize.Nine
