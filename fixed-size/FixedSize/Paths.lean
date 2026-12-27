import FixedSize.LowRank

/-!
# Many vertices with two hits

Without complete components every vertex lies on an induced path with three vertices. For a typical
independent `k`-set, two removals and two insertions make its centre a vertex with two hits.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Every vertex lies on an induced path with three vertices. This says that no component is a
complete graph, see `noncomplete_iff`. -/
def NoComplete : Prop := ∀ v, ∃ x u y, x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ ¬ G.Adj x y ∧
  (v = x ∨ v = u ∨ v = y)

/-- Ordered induced paths `(x, u, y)` with centre `u`. -/
def paths : Finset (V × V × V) := univ.filter fun p =>
  p.1 ≠ p.2.2 ∧ G.Adj p.2.1 p.1 ∧ G.Adj p.2.1 p.2.2 ∧ ¬ G.Adj p.1 p.2.2

/-- The number of selected vertices in the closed neighbourhood. -/
def ht (I : Finset V) (v : V) : ℕ := (I ∩ nb G v).card

variable {G}

theorem mem_paths {p : V × V × V} : p ∈ paths G ↔ p.1 ≠ p.2.2 ∧ G.Adj p.2.1 p.1 ∧
    G.Adj p.2.1 p.2.2 ∧ ¬ G.Adj p.1 p.2.2 := by simp [paths]

theorem NoComplete.two_le (h : NoComplete G) (v : V) : 2 ≤ cd G v := by
  obtain ⟨x, u, y, _, h1, h2, _, rfl | rfl | rfl⟩ := h v <;> rw [cd_eq] <;>
    refine Nat.succ_le_succ (card_pos.2 ?_)
  · exact ⟨u, mem_nbo.2 h1.symm⟩
  · exact ⟨x, mem_nbo.2 h1⟩
  · exact ⟨u, mem_nbo.2 h2.symm⟩

theorem excs_eq (k : ℕ) : excs G k = ∑ I ∈ ind G k, ∑ v, ((ht G I v - 1 : ℕ) : ℝ) := by
  rw [excs, FreeVolume.excess, S_ind]
  simp [FreeVolume.overlap, FreeVolume.hits, ht]

/-- Each vertex lies on at least two ordered paths. -/
theorem NoComplete.count (h : NoComplete G) : 2 * Fintype.card V ≤ 3 * (paths G).card := by
  have h1 : ∀ v : V, 2 ≤ ((paths G).filter fun p => v ∈ ({p.1, p.2.1, p.2.2} : Finset V)).card := by
    intro v
    obtain ⟨x, u, y, hxy, h1, h2, h3, hv⟩ := h v
    have hne : ((x, u, y) : V × V × V) ≠ (y, u, x) := fun e => hxy (congrArg Prod.fst e)
    rw [← card_pair hne]
    apply card_le_card
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · refine mem_filter.2 ⟨mem_paths.2 ⟨hxy, h1, h2, h3⟩, ?_⟩
      simp only [mem_insert, mem_singleton]; tauto
    · rw [mem_singleton.1 hp]
      refine mem_filter.2 ⟨mem_paths.2 ⟨hxy.symm, h2, h1, fun e => h3 e.symm⟩, ?_⟩
      simp only [mem_insert, mem_singleton]; tauto
  calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
    _ ≤ ∑ v : V, ((paths G).filter fun p => v ∈ ({p.1, p.2.1, p.2.2} : Finset V)).card :=
        sum_le_sum fun v _ => h1 v
    _ = ∑ p ∈ paths G, ({p.1, p.2.1, p.2.2} : Finset V).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [← card_filter]
        congr 1
        ext v; simp
    _ ≤ ∑ _p ∈ paths G, 3 := sum_le_sum fun p _ => card_le_three
    _ = 3 * (paths G).card := by simp [mul_comm]

section deg

variable {D : ℕ} (hD : ∀ v, cd G v ≤ D)
include hD

theorem nbo_card_le (v : V) : (nbo G v).card ≤ D := by
  have := hD v; rw [cd_eq] at this; omega

/-- A vertex lies on at most `3 D²` ordered paths. -/
theorem paths_through (w : V) :
    ((paths G).filter fun p => w = p.1 ∨ w = p.2.1 ∨ w = p.2.2).card ≤ 3 * D ^ 2 := by
  have c1 : (((nbo G w).sigma fun u => nbo G u)).card ≤ D ^ 2 := by
    rw [card_sigma, pow_two]
    calc ∑ u ∈ nbo G w, (nbo G u).card ≤ ∑ _u ∈ nbo G w, D :=
          sum_le_sum fun u _ => nbo_card_le hD u
      _ = (nbo G w).card * D := by simp
      _ ≤ D * D := Nat.mul_le_mul_right _ (nbo_card_le hD w)
  have c2 : (nbo G w ×ˢ nbo G w).card ≤ D ^ 2 := by
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (nbo_card_le hD w) (nbo_card_le hD w)
  have cov : ((paths G).filter fun p => w = p.1 ∨ w = p.2.1 ∨ w = p.2.2) ⊆
      (((nbo G w).sigma fun u => nbo G u).image fun q => (w, q.1, q.2)) ∪
      ((nbo G w ×ˢ nbo G w).image fun q => (q.1, w, q.2)) ∪
      (((nbo G w).sigma fun u => nbo G u).image fun q => (q.2, q.1, w)) := by
    rintro ⟨x, u, y⟩ hp
    obtain ⟨hp, hw⟩ := mem_filter.1 hp
    obtain ⟨_, h1, h2, _⟩ := mem_paths.1 hp
    simp only at h1 h2 hw
    simp only [mem_union, mem_image]
    rcases hw with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨⟨u, y⟩, mem_sigma.2 ⟨mem_nbo.2 h1.symm, mem_nbo.2 h2⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨(x, y), mem_product.2 ⟨mem_nbo.2 h1, mem_nbo.2 h2⟩, rfl⟩)
    · exact Or.inr ⟨⟨u, x⟩, mem_sigma.2 ⟨mem_nbo.2 h2.symm, mem_nbo.2 h1⟩, rfl⟩
  calc _ ≤ _ := card_le_card cov
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ D ^ 2 + D ^ 2 + D ^ 2 := Nat.add_le_add (Nat.add_le_add
        (card_image_le.trans c1) (card_image_le.trans c2)) (card_image_le.trans c1)
    _ = 3 * D ^ 2 := by ring

/-- Paths containing a vertex with at least two hits. -/
theorem paths_bad (I : Finset V) :
    ((paths G).filter fun p => 2 ≤ ht G I p.1 ∨ 2 ≤ ht G I p.2.1 ∨ 2 ≤ ht G I p.2.2).card ≤
      3 * D ^ 2 * ∑ v, (ht G I v - 1) := by
  have cov : ((paths G).filter fun p => 2 ≤ ht G I p.1 ∨ 2 ≤ ht G I p.2.1 ∨ 2 ≤ ht G I p.2.2) ⊆
      (univ.filter fun w => 2 ≤ ht G I w).biUnion
        (fun w => (paths G).filter fun p => w = p.1 ∨ w = p.2.1 ∨ w = p.2.2) := by
    intro p hp
    obtain ⟨hp, h⟩ := mem_filter.1 hp
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    rcases h with h | h | h
    · exact ⟨_, h, hp, Or.inl rfl⟩
    · exact ⟨_, h, hp, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, h, hp, Or.inr (Or.inr rfl)⟩
  calc _ ≤ _ := card_le_card cov
    _ ≤ (univ.filter fun w => 2 ≤ ht G I w).card * (3 * D ^ 2) :=
        card_biUnion_le_card_mul _ _ _ fun w _ => paths_through hD w
    _ = 3 * D ^ 2 * ∑ v ∈ univ with 2 ≤ ht G I v, 1 := by simp [mul_comm]
    _ ≤ 3 * D ^ 2 * ∑ v ∈ univ with 2 ≤ ht G I v, (ht G I v - 1) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun v hv => by have := (mem_filter.1 hv).2; omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))

end deg

/-- Paths whose ends are selected and whose centre has two or three hits. -/
theorem paths_new (J : Finset V) :
    ((paths G).filter fun p => p.1 ∈ J ∧ p.2.2 ∈ J ∧ ht G J p.2.1 ≤ 3).card ≤
      3 * ∑ v, (ht G J v - 1) := by
  have cov : ((paths G).filter fun p => p.1 ∈ J ∧ p.2.2 ∈ J ∧ ht G J p.2.1 ≤ 3) ⊆
      ((univ.filter fun u => ht G J u ≤ 3).sigma fun u => (J ∩ nb G u).offDiag).image
        (fun q => (q.2.1, q.1, q.2.2)) := by
    rintro ⟨x, u, y⟩ hp
    obtain ⟨hp, h1, h2, h3⟩ := mem_filter.1 hp
    obtain ⟨h4, h5, h6, _⟩ := mem_paths.1 hp
    simp only at h1 h2 h3 h4 h5 h6
    refine mem_image.2 ⟨⟨u, (x, y)⟩, mem_sigma.2 ⟨by simpa using h3, mem_offDiag.2 ⟨?_, ?_, h4⟩⟩, rfl⟩
    · exact mem_inter.2 ⟨h1, mem_nb.2 (Or.inr h5)⟩
    · exact mem_inter.2 ⟨h2, mem_nb.2 (Or.inr h6)⟩
  refine (card_le_card cov).trans (card_image_le.trans ?_)
  rw [card_sigma, mul_sum]
  refine le_trans (sum_le_sum fun u hu => ?_) (sum_le_sum_of_subset (filter_subset _ _))
  have hu := (mem_filter.1 hu).2
  rw [offDiag_card]
  change ht G J u * ht G J u - ht G J u ≤ 3 * (ht G J u - 1)
  generalize ht G J u = r at hu
  interval_cases r <;> norm_num

/-- Remove `r, s` and insert `x, y`. -/
theorem replace_mem {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {x y r s : V} (hxy : x ≠ y)
    (ha : ¬ G.Adj x y) (hr : r ∈ I) (hs : s ∈ I) (hrs : r ≠ s)
    (h : ∀ a ∈ I, a ≠ r → a ≠ s → a ∉ nb G x ∧ a ∉ nb G y) :
    (I \ {r, s}) ∪ {x, y} ∈ ind G k ∧ (((I \ {r, s}) ∪ {x, y}) \ {x, y}) ∪ {r, s} = I := by
  obtain ⟨hi, hk⟩ := mem_ind.1 hI
  have hsub : ({r, s} : Finset V) ⊆ I := by
    intro a h; rcases mem_insert.1 h with rfl | h
    · exact hr
    · rw [mem_singleton.1 h]; exact hs
  have h' : ∀ a ∈ I \ {r, s}, a ∉ nb G x ∧ a ∉ nb G y := by
    intro a hm
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hm
    exact h a hm.1 hm.2.1 hm.2.2
  have hdis : Disjoint (I \ {r, s}) ({x, y} : Finset V) := by
    rw [disjoint_left]
    intro a hm hb
    rcases mem_insert.1 hb with rfl | hb
    · exact (h' a hm).1 (self_mem_nb G a)
    · rw [mem_singleton] at hb; subst hb; exact (h' a hm).2 (self_mem_nb G a)
  refine ⟨mem_ind.2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha' b hb
    simp only [mem_union, mem_insert, mem_singleton] at ha' hb
    rcases ha' with ha' | rfl | rfl <;> rcases hb with hb | rfl | rfl
    · exact hi a (mem_sdiff.1 ha').1 b (mem_sdiff.1 hb).1
    · exact fun e => (h' a ha').1 (mem_nb.2 (Or.inr e.symm))
    · exact fun e => (h' a ha').2 (mem_nb.2 (Or.inr e.symm))
    · exact fun e => (h' b hb).1 (mem_nb.2 (Or.inr e))
    · exact G.irrefl
    · exact ha
    · exact fun e => (h' b hb).2 (mem_nb.2 (Or.inr e))
    · exact fun e => ha e.symm
    · exact G.irrefl
  · rw [card_union_of_disjoint hdis, card_sdiff_of_subset hsub, card_pair hrs, card_pair hxy]
    have := card_le_card hsub
    rw [card_pair hrs] at this
    omega
  · rw [union_sdiff_cancel_right hdis, sdiff_union_of_subset hsub]

/-- The weight of a removed vertex `r` relative to an inserted vertex `x`. -/
def share (G : SimpleGraph V) (k : ℕ) (x r : V) : ℝ :=
  if r ∈ nb G x then 1 else 1 / ((k : ℝ) - 1)

theorem share_nonneg {k : ℕ} (hk : 2 ≤ k) (x r : V) : 0 ≤ share G k x r := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold share; split_ifs
  · exact zero_le_one
  · exact one_div_nonneg.2 (by linarith)

theorem share_ge {k : ℕ} (hk : 2 ≤ k) (x r : V) : 1 / ((k : ℝ) - 1) ≤ share G k x r := by
  have : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold share; split_ifs
  · rw [div_le_one (by linarith)]; linarith
  · exact le_rfl

/-- The admissible pairs of removed vertices. -/
def removals (G : SimpleGraph V) (I : Finset V) (x y : V) : Finset (V × V) :=
  univ.filter fun q => q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 ≠ q.2 ∧
    ∀ a ∈ I, a ≠ q.1 → a ≠ q.2 → a ∉ nb G x ∧ a ∉ nb G y

theorem removals_weight {k : ℕ} (hk : 2 ≤ k) {I : Finset V} (hI : I.card = k) {x y : V}
    (hx : ht G I x ≤ 1) (hy : ht G I y ≤ 1) :
    1 ≤ ∑ q ∈ removals G I x y, share G k x q.1 * share G k y q.2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (0 : ℝ) < k - 1 := by linarith
  have nn : ∀ q ∈ removals G I x y, 0 ≤ share G k x q.1 * share G k y q.2 := fun q _ =>
    mul_nonneg (share_nonneg hk _ _) (share_nonneg hk _ _)
  have cast1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have ux : ∀ a ∈ I, ∀ b ∈ I, a ∈ nb G x → b ∈ nb G x → a = b := fun a ha b hb h1 h2 =>
    card_le_one.1 hx a (mem_inter.2 ⟨ha, h1⟩) b (mem_inter.2 ⟨hb, h2⟩)
  have uy : ∀ a ∈ I, ∀ b ∈ I, a ∈ nb G y → b ∈ nb G y → a = b := fun a ha b hb h1 h2 =>
    card_le_one.1 hy a (mem_inter.2 ⟨ha, h1⟩) b (mem_inter.2 ⟨hb, h2⟩)
  by_cases hX : ∃ r ∈ I, r ∈ nb G x
  · obtain ⟨r, hr, hrx⟩ := hX
    have sr : share G k x r = 1 := ite_eq_left hrx
    by_cases hY : ∃ t ∈ I, t ∈ nb G y ∧ t ≠ r
    · obtain ⟨t, ht', hty, htr⟩ := hY
      have st : share G k y t = 1 := ite_eq_left hty
      have hm : (r, t) ∈ removals G I x y := by
        simp only [removals, mem_filter, mem_univ, true_and]
        exact ⟨hr, ht', htr.symm, fun a ha h1 h2 =>
          ⟨fun h => h1 (ux a ha r hr h hrx), fun h => h2 (uy a ha t ht' h hty)⟩⟩
      have := single_le_sum nn hm
      simp only [sr, st, mul_one] at this
      exact this
    · push Not at hY
      have hsub : (I.erase r).image (fun t => (r, t)) ⊆ removals G I x y := by
        intro q hq
        obtain ⟨t, ht', rfl⟩ := mem_image.1 hq
        obtain ⟨h1, h2⟩ := mem_erase.1 ht'
        simp only [removals, mem_filter, mem_univ, true_and]
        exact ⟨hr, h2, h1.symm, fun a ha h3 _ =>
          ⟨fun h => h3 (ux a ha r hr h hrx), fun h => h3 (hY a ha h)⟩⟩
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => nn q hq)
      rw [sum_image (by intro a _ b _ h; exact congrArg Prod.snd h)]
      calc (1 : ℝ) = (I.erase r).card • (1 / ((k : ℝ) - 1)) := by
            rw [card_erase_of_mem hr, hI, nsmul_eq_mul, cast1]; field_simp
        _ ≤ _ := card_nsmul_le_sum _ _ _ fun t _ => by
            simp only [sr, one_mul]; exact share_ge hk _ _
  · push Not at hX
    by_cases hY : ∃ t ∈ I, t ∈ nb G y
    · obtain ⟨t, ht', hty⟩ := hY
      have st : share G k y t = 1 := ite_eq_left hty
      have hsub : (I.erase t).image (fun r => (r, t)) ⊆ removals G I x y := by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := mem_image.1 hq
        obtain ⟨h1, h2⟩ := mem_erase.1 hr
        simp only [removals, mem_filter, mem_univ, true_and]
        exact ⟨h2, ht', h1, fun a ha _ h3 => ⟨hX a ha, fun h => h3 (uy a ha t ht' h hty)⟩⟩
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => nn q hq)
      rw [sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
      calc (1 : ℝ) = (I.erase t).card • (1 / ((k : ℝ) - 1)) := by
            rw [card_erase_of_mem ht', hI, nsmul_eq_mul, cast1]; field_simp
        _ ≤ _ := card_nsmul_le_sum _ _ _ fun r _ => by
            simp only [st, mul_one]; exact share_ge hk _ _
    · push Not at hY
      have hsub : I.offDiag ⊆ removals G I x y := by
        intro q hq
        obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hq
        simp only [removals, mem_filter, mem_univ, true_and]
        exact ⟨h1, h2, h3, fun a ha _ _ => ⟨hX a ha, hY a ha⟩⟩
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => nn q hq)
      calc (1 : ℝ) ≤ I.offDiag.card • (1 / ((k : ℝ) - 1) * (1 / ((k : ℝ) - 1))) := by
            have e : ((k * k - k : ℕ) : ℝ) = k * (k - 1) := by
              rw [Nat.cast_sub (Nat.le_mul_self k)]; push_cast; ring
            rw [offDiag_card, hI, nsmul_eq_mul, e, ← sub_nonneg]
            have : (k : ℝ) * (k - 1) * (1 / (k - 1) * (1 / (k - 1))) - 1 = 1 / (k - 1) := by
              field_simp; ring
            rw [this]; positivity
        _ ≤ _ := card_nsmul_le_sum _ _ _ fun q _ =>
            mul_le_mul (share_ge hk _ _) (share_ge hk _ _) (by positivity) (share_nonneg hk _ _)

/-- **Many vertices have two hits.** -/
theorem NoComplete.overlap_large (h : NoComplete G) {D : ℕ} (hD : ∀ v, cd G v ≤ D) {k : ℕ}
    (hk : 2 ≤ k) (hn : Fintype.card V ≤ 4 * D * (k - 1)) :
    (Fintype.card V : ℝ) * indCount G k ≤ 117 * D ^ 2 * excs G k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have k1 : (0 : ℝ) < k - 1 := by linarith
  have cast1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hn' : (Fintype.card V : ℝ) ≤ 4 * D * (k - 1) := by
    rw [← cast1]; exact_mod_cast hn
  -- total weight of the removed vertices
  have tot (x : V) : ∑ r, share G k x r ≤ 5 * D := by
    calc ∑ r, share G k x r ≤ ∑ r, ((if r ∈ nb G x then 1 else 0) + 1 / ((k : ℝ) - 1)) := by
          refine sum_le_sum fun r _ => ?_
          unfold share; split_ifs
          · linarith [one_div_pos.2 k1]
          · linarith
      _ = (cd G x : ℝ) + Fintype.card V / ((k : ℝ) - 1) := by
          rw [sum_add_distrib, sum_ite_mem, univ_inter]
          simp [cd, div_eq_mul_inv]
      _ ≤ D + 4 * D := by
          refine add_le_add (by exact_mod_cast hD x) ?_
          rw [div_le_iff₀ k1]; exact hn'
      _ = 5 * D := by ring
  -- the good pairs
  have good (p : V × V × V) (hp : p ∈ paths G) :
      (((ind G k).filter fun I => ¬ (2 ≤ ht G I p.1 ∨ 2 ≤ ht G I p.2.1 ∨ 2 ≤ ht G I p.2.2)).card : ℝ)
        ≤ 25 * D ^ 2 * ((ind G k).filter fun J => p.1 ∈ J ∧ p.2.2 ∈ J ∧ ht G J p.2.1 ≤ 3).card := by
    obtain ⟨x, u, y⟩ := p
    obtain ⟨hxy, hux, huy, hna⟩ := mem_paths.1 hp
    simp only at hxy hux huy hna ⊢
    set N : ℝ := (((ind G k).filter fun J => x ∈ J ∧ y ∈ J ∧ ht G J u ≤ 3).card : ℝ) with hN
    set A := (ind G k).filter fun I => ¬ (2 ≤ ht G I x ∨ 2 ≤ ht G I u ∨ 2 ≤ ht G I y) with hA
    calc (A.card : ℝ) = ∑ I ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ I ∈ A, ∑ q ∈ removals G I x y, share G k x q.1 * share G k y q.2 := by
          refine sum_le_sum fun I hI => ?_
          obtain ⟨hI, hg⟩ := mem_filter.1 hI
          push Not at hg
          exact removals_weight hk (mem_ind.1 hI).2 (by omega) (by omega)
      _ = ∑ q : V × V, ∑ I ∈ A with q ∈ removals G I x y, share G k x q.1 * share G k y q.2 := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun I _ => ?_
          rw [← sum_filter]
          exact sum_congr (by ext; simp) fun _ _ => rfl
      _ ≤ ∑ q : V × V, N * (share G k x q.1 * share G k y q.2) := by
          refine sum_le_sum fun q _ => ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (share_nonneg hk _ _) (share_nonneg hk _ _))
          rw [hN]
          have key : ∀ I ∈ A.filter (fun I => q ∈ removals G I x y),
              (I \ {q.1, q.2}) ∪ {x, y} ∈ ind G k ∧
              (((I \ {q.1, q.2}) ∪ {x, y}) \ {x, y}) ∪ {q.1, q.2} = I ∧ ht G I u ≤ 1 := by
            intro I hI
            obtain ⟨hI, hq⟩ := mem_filter.1 hI
            obtain ⟨hI, hg⟩ := mem_filter.1 hI
            push Not at hg
            simp only [removals, mem_filter, mem_univ, true_and] at hq
            have := replace_mem hI hxy hna hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
            exact ⟨this.1, this.2, by omega⟩
          refine Nat.cast_le.2 (card_le_card_of_injOn (fun I => (I \ {q.1, q.2}) ∪ {x, y}) ?_ ?_)
          · intro I hI
            obtain ⟨k1, _, k3⟩ := key I hI
            refine mem_coe.2 (mem_filter.2 ⟨k1, by simp, by simp, ?_⟩)
            have : ((I \ {q.1, q.2}) ∪ {x, y}) ∩ nb G u ⊆ (I ∩ nb G u) ∪ {x, y} := by
              intro a ha
              simp only [mem_inter, mem_union, mem_sdiff, mem_insert, mem_singleton] at ha ⊢
              tauto
            refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
            have h2 := card_le_two (a := x) (b := y)
            change ht G I u + _ ≤ 3
            omega
          · intro I hI I' hI' he
            rw [← (key I hI).2.1, ← (key I' hI').2.1]
            exact congrArg (fun J => (J \ {x, y}) ∪ {q.1, q.2}) he
      _ = N * ((∑ r, share G k x r) * ∑ r, share G k y r) := by
          rw [← mul_sum, sum_mul_sum, ← univ_product_univ, sum_product]
      _ ≤ N * ((5 * D) * (5 * D)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul (tot x) (tot y) (sum_nonneg fun r _ => share_nonneg hk _ _)
            (by positivity)
      _ = 25 * D ^ 2 * N := by ring
  -- double counting
  have swap (P : Finset V → V × V × V → Prop) :
      ∑ p ∈ paths G, (((ind G k).filter fun I => P I p).card : ℝ) =
        ∑ I ∈ ind G k, (((paths G).filter fun p => P I p).card : ℝ) := by
    simp_rw [card_filter]
    push_cast
    rw [sum_comm]
  have tot2 : ((paths G).card : ℝ) * indCount G k ≤ 78 * D ^ 2 * excs G k := by
    calc ((paths G).card : ℝ) * indCount G k = ∑ p ∈ paths G,
          ((((ind G k).filter fun I =>
            (2 ≤ ht G I p.1 ∨ 2 ≤ ht G I p.2.1 ∨ 2 ≤ ht G I p.2.2)).card : ℝ) +
          (((ind G k).filter fun I =>
            ¬ (2 ≤ ht G I p.1 ∨ 2 ≤ ht G I p.2.1 ∨ 2 ≤ ht G I p.2.2)).card : ℝ)) := by
          rw [sum_congr rfl (g := fun _ => (indCount G k : ℝ)) (fun p _ => by
            rw [← Nat.cast_add, card_filter_add_card_filter_not]; rfl)]
          simp
      _ ≤ ∑ p ∈ paths G, ((((ind G k).filter fun I =>
            (2 ≤ ht G I p.1 ∨ 2 ≤ ht G I p.2.1 ∨ 2 ≤ ht G I p.2.2)).card : ℝ) +
          25 * D ^ 2 *
            ((ind G k).filter fun J => p.1 ∈ J ∧ p.2.2 ∈ J ∧ ht G J p.2.1 ≤ 3).card) :=
          sum_le_sum fun p hp => add_le_add le_rfl (good p hp)
      _ = ∑ I ∈ ind G k, (((paths G).filter fun p =>
            (2 ≤ ht G I p.1 ∨ 2 ≤ ht G I p.2.1 ∨ 2 ≤ ht G I p.2.2)).card : ℝ) +
          25 * D ^ 2 * ∑ J ∈ ind G k, (((paths G).filter fun p =>
            p.1 ∈ J ∧ p.2.2 ∈ J ∧ ht G J p.2.1 ≤ 3).card : ℝ) := by
          rw [sum_add_distrib, ← mul_sum]
          congr 1
          · convert swap (fun I p => 2 ≤ ht G I p.1 ∨ 2 ≤ ht G I p.2.1 ∨ 2 ≤ ht G I p.2.2)
          · congr 1
            convert swap (fun J p => p.1 ∈ J ∧ p.2.2 ∈ J ∧ ht G J p.2.1 ≤ 3)
      _ ≤ ∑ I ∈ ind G k, (3 * D ^ 2 * ∑ v, ((ht G I v - 1 : ℕ) : ℝ)) +
          25 * D ^ 2 * ∑ J ∈ ind G k, (3 * ∑ v, ((ht G J v - 1 : ℕ) : ℝ)) := by
          refine add_le_add (sum_le_sum fun I _ => by exact_mod_cast paths_bad hD I)
            (mul_le_mul_of_nonneg_left (sum_le_sum fun J _ => by exact_mod_cast paths_new J)
              (by positivity))
      _ = 78 * D ^ 2 * excs G k := by
          rw [← mul_sum, ← mul_sum, ← excs_eq]; ring
  have hc : (2 : ℝ) * Fintype.card V ≤ 3 * (paths G).card := by exact_mod_cast h.count
  have := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (indCount G k))
  linarith

end FixedSize
