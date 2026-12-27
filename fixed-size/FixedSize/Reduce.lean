import FixedSize.Paths

/-!
# The swap identity and the reduction to the overlap inequality
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The test function `1 / (c + s_v)`. -/
def fr (G : SimpleGraph V) (c : ℝ) (v : V) : ℝ := 1 / (c + cd G v)

theorem fr_change {c c' δ : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (h1 : c ≤ c' + δ) (h2 : c' ≤ c + δ)
    {x y : V} (hx : 2 ≤ cd G x) (hy : 2 ≤ cd G y) :
    -(δ / 4) ≤ (fr G c x - fr G c y) - (fr G c' x - fr G c' y) := by
  have hx' : (2 : ℝ) ≤ cd G x := by exact_mod_cast hx
  have hy' : (2 : ℝ) ≤ cd G y := by exact_mod_cast hy
  have key (s : ℝ) (hs : 2 ≤ s) (c c' : ℝ) (hc : 0 ≤ c) (hcc : c ≤ c') (hd : c' ≤ c + δ) :
      0 ≤ 1 / (c + s) - 1 / (c' + s) ∧ 1 / (c + s) - 1 / (c' + s) ≤ δ / 4 := by
    have p1 : 0 < c + s := by linarith
    have p2 : 0 < c' + s := by linarith
    have e : 1 / (c + s) - 1 / (c' + s) = (c' - c) / ((c + s) * (c' + s)) := by
      field_simp; ring
    rw [e]
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 4 ≤ (c + s) * (c' + s) := by nlinarith
      nlinarith
  unfold fr
  rcases le_total c c' with h | h
  · have a := key _ hx' c c' hc h h2
    have b := key _ hy' c c' hc h h2
    linarith
  · have a := key _ hx' c' c hc' h h1
    have b := key _ hy' c' c hc' h h1
    linarith

theorem swap_mem {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {x y : V} (hx : x ∈ I)
    (h : Disjoint (I.erase x) (nb G y)) :
    insert y (I.erase x) ∈ ind G k ∧ insert x ((insert y (I.erase x)).erase y) = I := by
  obtain ⟨hi, hk⟩ := mem_ind.1 hI
  have hy : y ∉ I.erase x := fun e => disjoint_left.1 h e (self_mem_nb G y)
  have hn : ∀ a ∈ I.erase x, ¬ G.Adj y a := fun a ha e =>
    disjoint_left.1 h ha (mem_nb.2 (Or.inr e))
  refine ⟨mem_ind.2 ⟨?_, ?_⟩, by rw [erase_insert hy, insert_erase hx]⟩
  · intro a ha b hb
    rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
    · rw [ha', hb']; exact G.irrefl
    · rw [ha']; exact hn b hb'
    · rw [hb']; exact fun e => hn a ha' e.symm
    · exact hi a (mem_of_mem_erase ha') b (mem_of_mem_erase hb')
  · rw [card_insert_of_notMem hy, card_erase_of_mem hx]
    have := card_pos.2 ⟨x, hx⟩
    omega

theorem ratio_swap {D : ℕ} (hD : ∀ v, cd G v ≤ D) {k : ℕ} (hk : 0 < k) {I J : Finset V} {x : V}
    (h : I \ J ⊆ {x}) : ratio G k J ≤ ratio G k I + D / k := by
  have h1 := card_le_card (avail_exchange (G := G) I J)
  have h2 := card_union_le (FreeVolume.avail G I) ((I \ J).biUnion (nb G))
  have h3 : ((I \ J).biUnion (nb G)).card ≤ (I \ J).card * D :=
    card_biUnion_le_card_mul _ _ _ fun v _ => hD v
  have h4 := card_le_card h
  rw [card_singleton] at h4
  have h5 : (FreeVolume.avail G J).card ≤ (FreeVolume.avail G I).card + D := by nlinarith
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold ratio
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h5) hk'.le

/-- Pairs that can be swapped contribute little on average. -/
theorem swap_error {D k : ℕ} (hD : ∀ v, cd G v ≤ D) (h2 : ∀ v, 2 ≤ cd G v) (hk : 0 < k)
    (P : Finset V → V → V → Prop)
    (hP : ∀ I ∈ ind G k, ∀ x y, P I x y → x ∈ I ∧ Disjoint (I.erase x) (nb G y) ∧
      P (insert y (I.erase x)) y x) {M : ℝ}
    (hM : ∀ I ∈ ind G k, ((univ.filter fun q : V × V => P I q.1 q.2).card : ℝ) ≤ M) :
    -(D / (8 * k) * M * indCount G k) ≤
      ∑ I ∈ ind G k, ∑ q ∈ univ.filter (fun q : V × V => P I q.1 q.2),
        (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) := by
  set T := (ind G k).sigma (fun I => univ.filter (fun q : V × V => P I q.1 q.2)) with hT
  let σ : (Σ _ : Finset V, V × V) → (Σ _ : Finset V, V × V) := fun t =>
    ⟨insert t.2.2 (t.1.erase t.2.1), (t.2.2, t.2.1)⟩
  let g : (Σ _ : Finset V, V × V) → ℝ := fun t =>
    fr G (ratio G k t.1) t.2.1 - fr G (ratio G k t.1) t.2.2
  have fact : ∀ t ∈ T, t.1 ∈ ind G k ∧ P t.1 t.2.1 t.2.2 := fun t ht => by
    obtain ⟨a, b⟩ := mem_sigma.1 ht
    exact ⟨a, (mem_filter.1 b).2⟩
  have m1 : ∀ t ∈ T, σ t ∈ T := by
    intro t ht
    obtain ⟨a, b⟩ := fact t ht
    obtain ⟨c, d, e⟩ := hP _ a _ _ b
    exact mem_sigma.2 ⟨(swap_mem a c d).1, mem_filter.2 ⟨mem_univ _, e⟩⟩
  have m2 : ∀ t ∈ T, σ (σ t) = t := by
    intro t ht
    obtain ⟨a, b⟩ := fact t ht
    obtain ⟨c, d, e⟩ := hP _ a _ _ b
    obtain ⟨I, x, y⟩ := t
    exact Sigma.ext (swap_mem a c d).2 HEq.rfl
  have hs : ∑ t ∈ T, g (σ t) = ∑ t ∈ T, g t :=
    sum_bij' (fun t _ => σ t) (fun t _ => σ t) m1 m1 m2 m2 (fun _ _ => rfl)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have low : ∀ t ∈ T, -(D / k / 4 : ℝ) ≤ g t + g (σ t) := by
    intro t ht
    obtain ⟨a, b⟩ := fact t ht
    obtain ⟨c, d, e⟩ := hP _ a _ _ b
    have r1 : ratio G k (insert t.2.2 (t.1.erase t.2.1)) ≤ ratio G k t.1 + D / k := by
      refine ratio_swap hD hk (x := t.2.1) fun z hz => ?_
      obtain ⟨hz, hn⟩ := mem_sdiff.1 hz
      by_contra h
      rw [mem_singleton] at h
      exact hn (mem_insert_of_mem (mem_erase.2 ⟨h, hz⟩))
    have r2 : ratio G k t.1 ≤ ratio G k (insert t.2.2 (t.1.erase t.2.1)) + D / k := by
      refine ratio_swap hD hk (x := t.2.2) fun z hz => ?_
      obtain ⟨hz, hn⟩ := mem_sdiff.1 hz
      rcases mem_insert.1 hz with h | h
      · exact mem_singleton.2 h
      · exact absurd (mem_of_mem_erase h) hn
    have := fr_change (G := G) (ratio_nonneg k t.1)
      (ratio_nonneg k (insert t.2.2 (t.1.erase t.2.1))) r2 r1 (h2 t.2.1) (h2 t.2.2)
    simp only [g, σ]
    linarith
  have s1 := card_nsmul_le_sum _ _ _ low
  rw [sum_add_distrib, hs, nsmul_eq_mul] at s1
  have cT : (T.card : ℝ) ≤ M * indCount G k := by
    rw [hT, card_sigma, Nat.cast_sum]
    refine (sum_le_sum hM).trans ?_
    simp [indCount, mul_comm]
  have e : ∑ I ∈ ind G k, ∑ q ∈ univ.filter (fun q : V × V => P I q.1 q.2),
      (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) = ∑ t ∈ T, g t := by
    rw [hT, sum_sigma]
  rw [e]
  have d0 : (0 : ℝ) ≤ D / k / 4 := by positivity
  have s2 := mul_le_mul_of_nonneg_right cT d0
  have e2 : (D / (8 * k) * M * indCount G k : ℝ) = M * indCount G k * (D / k / 4) / 2 := by
    field_simp; ring
  rw [e2]
  linarith

theorem hits_eq {I : Finset V} {u : V} (hu : u ∉ I) : FreeVolume.hits G I u = sel G I u := by
  ext a
  simp only [FreeVolume.hits, mem_inter, mem_nb, mem_sel]
  constructor
  · rintro ⟨h, rfl | h'⟩
    · exact absurd h hu
    · exact ⟨h, h'⟩
  · exact fun h => ⟨h.1, Or.inr h.2⟩

theorem hits_mem {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {u : V} (hu : u ∈ I) :
    FreeVolume.hits G I u = {u} := by
  ext a
  simp only [FreeVolume.hits, mem_inter, mem_nb, mem_singleton]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact h'
    · exact absurd h' ((mem_ind.1 hI).1 u hu a h)
  · rintro rfl; exact ⟨hu, Or.inl rfl⟩

theorem signed_gain {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) :
    FreeVolume.signed G (fun _ => 1) (fr G (ratio G k I)) I = ∑ v, gainAt G k I v := by
  unfold FreeVolume.signed gainAt
  refine sum_congr rfl fun u _ => ?_
  rw [one_mul]
  by_cases hu : u ∈ I
  · rw [hits_mem hI hu, sel_empty_of_mem hI hu]; simp
  · rw [hits_eq hu]; rfl

theorem excs_sel (k : ℕ) :
    excs G k = ∑ I ∈ ind G k, ∑ v, (((sel G I v).card - 1 : ℕ) : ℝ) := by
  rw [excs, FreeVolume.excess, S_ind]
  refine sum_congr rfl fun I hI => ?_
  rw [FreeVolume.overlap]
  refine sum_congr rfl fun u _ => ?_
  rw [one_mul]
  by_cases hu : u ∈ I
  · rw [hits_mem hI hu, sel_empty_of_mem hI hu]; simp
  · rw [hits_eq hu]

/-- Pairs `(x, y)` where `x` is the only hit of `y`. -/
def Priv (G : SimpleGraph V) (I : Finset V) (x y : V) : Prop :=
  x ∈ I ∧ y ∈ nb G x ∧ Disjoint (I.erase x) (nb G y)

/-- Pairs of a selected and an available vertex. -/
def Avl (G : SimpleGraph V) (I : Finset V) (x y : V) : Prop :=
  x ∈ I ∧ y ∈ FreeVolume.avail G I

theorem mem_avail {I : Finset V} {y : V} : y ∈ FreeVolume.avail G I ↔ Disjoint I (nb G y) := by
  simp [FreeVolume.avail]

/-- **The swap identity.** -/
theorem swap_identity {k : ℕ} (hk : 0 < k) {I : Finset V} (hI : I ∈ ind G k) :
    (k : ℝ) - ∑ v, fr G (ratio G k I) v = ∑ v, gainAt G k I v +
      ∑ q ∈ univ.filter (fun q : V × V => Priv G I q.1 q.2),
        (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) +
      1 / k * ∑ q ∈ univ.filter (fun q : V × V => Avl G I q.1 q.2),
        (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) := by
  set c := ratio G k I with hc
  set f := fr G c with hf
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hcard := (mem_ind.1 hI).2
  have b := FreeVolume.signed_balance G (fun _ => 1) f I
  rw [signed_gain hI] at b
  simp only [one_mul, sN_one] at b
  have e1 : ∑ a ∈ I, FreeVolume.trade G (fun _ => 1) f I a =
      ∑ q ∈ univ.filter (fun q : V × V => Priv G I q.1 q.2), (f q.1 - f q.2) := by
    rw [sum_filter, Fintype.sum_prod_type]
    have : ∀ a ∈ (univ : Finset V), a ∉ I →
        ∑ y, (if Priv G I a y then f a - f y else 0) = 0 := fun a _ ha =>
      sum_eq_zero fun y _ => ite_eq_right fun h => ha h.1
    rw [← sum_subset (subset_univ I) this]
    refine sum_congr rfl fun a ha => ?_
    rw [FreeVolume.trade, ← sum_filter, ← sum_filter]
    refine sum_congr ?_ fun _ _ => by rw [one_mul]
    ext y; simp [Priv, ha]
  have e2 : ∑ q ∈ univ.filter (fun q : V × V => Avl G I q.1 q.2), (f q.1 - f q.2) =
      (FreeVolume.avail G I).card * ∑ a ∈ I, f a - k * ∑ y ∈ FreeVolume.avail G I, f y := by
    have : univ.filter (fun q : V × V => Avl G I q.1 q.2) = I ×ˢ FreeVolume.avail G I := by
      ext q; rw [mem_filter, mem_product]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [this, sum_product]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum]
  have e3 : ∑ a ∈ I, (cd G a : ℝ) * f a = k - c * ∑ a ∈ I, f a := by
    rw [mul_sum, ← hcard, card_eq_sum_ones, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    have p1 : (0 : ℝ) < cd G a := Nat.cast_pos.2 (cd_pos a)
    have p2 : 0 ≤ c := ratio_nonneg k I
    have : c + cd G a ≠ 0 := by positivity
    simp only [hf, fr, Nat.cast_one]
    field_simp
    ring
  have e4 : 1 / (k : ℝ) * ((FreeVolume.avail G I).card * ∑ a ∈ I, f a -
      k * ∑ y ∈ FreeVolume.avail G I, f y) =
      c * ∑ a ∈ I, f a - ∑ y ∈ FreeVolume.avail G I, f y := by
    rw [hc, ratio]; field_simp
  rw [← e1, e2, e4]
  rw [e3] at b
  linarith

theorem avail_sum (k : ℕ) : ∑ I ∈ ind G k, ((FreeVolume.avail G I).card : ℝ) =
    (k + 1) * indCount G (k + 1) := by
  rw [← coeff_ind, ← FreeVolume.extensions, S_ind]
  simp [FreeVolume.free]

theorem priv_error {D k : ℕ} (hD : ∀ v, cd G v ≤ D) (h2 : ∀ v, 2 ≤ cd G v) (hk : 0 < k) :
    -(D ^ 2 / 8 * indCount G k : ℝ) ≤
      ∑ I ∈ ind G k, ∑ q ∈ univ.filter (fun q : V × V => Priv G I q.1 q.2),
        (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have := swap_error hD h2 hk (Priv G) (M := k * D) ?_ ?_
  · refine le_trans (le_of_eq ?_) this
    field_simp
  · rintro I hI x y ⟨h1, h3, h4⟩
    have hy : y ∉ I.erase x := fun e => disjoint_left.1 h4 e (self_mem_nb G y)
    refine ⟨h1, h4, mem_insert_self _ _, mem_nb_comm.1 h3, ?_⟩
    rw [erase_insert hy, disjoint_left]
    intro a ha hax
    rcases mem_nb.1 hax with rfl | h
    · exact notMem_erase _ _ ha
    · exact (mem_ind.1 hI).1 x h1 a (mem_of_mem_erase ha) h
  · intro I hI
    have hsub : univ.filter (fun q : V × V => Priv G I q.1 q.2) ⊆
        (I.sigma fun x => nb G x).image fun t => (t.1, t.2) := by
      rintro ⟨x, y⟩ hq
      obtain ⟨h1, h3, _⟩ := (mem_filter.1 hq).2
      exact mem_image.2 ⟨⟨x, y⟩, mem_sigma.2 ⟨h1, h3⟩, rfl⟩
    have h3 := (card_le_card hsub).trans card_image_le
    rw [card_sigma] at h3
    have h4 : ∑ x ∈ I, (nb G x).card ≤ I.card * D := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun x _ => hD x
    rw [(mem_ind.1 hI).2] at h4
    exact_mod_cast h3.trans h4

theorem avl_error {D k : ℕ} (hD : ∀ v, cd G v ≤ D) (h2 : ∀ v, 2 ≤ cd G v) (hk : 0 < k)
    (hn : Fintype.card V ≤ 4 * D * k) :
    -(D ^ 2 / 2 * indCount G k : ℝ) ≤
      1 / k * ∑ I ∈ ind G k, ∑ q ∈ univ.filter (fun q : V × V => Avl G I q.1 q.2),
        (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have := swap_error hD h2 hk (Avl G) (M := k * (4 * D * k)) ?_ ?_
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (one_div_nonneg.2 hk'.le))
    field_simp; ring
  · rintro I hI x y ⟨h1, h3⟩
    rw [mem_avail] at h3
    have h4 := disjoint_of_subset_left (erase_subset x I) h3
    have hy : y ∉ I.erase x := fun e => disjoint_left.1 h4 e (self_mem_nb G y)
    refine ⟨h1, h4, mem_insert_self _ _, ?_⟩
    rw [mem_avail, disjoint_left]
    intro a ha hax
    rcases mem_insert.1 ha with rfl | ha
    · exact disjoint_left.1 h3 h1 (mem_nb_comm.1 hax)
    · rcases mem_nb.1 hax with rfl | h
      · exact notMem_erase _ _ ha
      · exact (mem_ind.1 hI).1 x h1 a (mem_of_mem_erase ha) h
  · intro I hI
    have : univ.filter (fun q : V × V => Avl G I q.1 q.2) = I ×ˢ FreeVolume.avail G I := by
      ext q; rw [mem_filter, mem_product]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [this, card_product, (mem_ind.1 hI).2]
    have h3 := (card_le_univ (FreeVolume.avail G I)).trans hn
    exact_mod_cast Nat.mul_le_mul_left k h3

/-- Jensen's inequality for `1 / (c + s)`. -/
theorem mean_recip {α : Type*} (A : Finset α) (hA : A.Nonempty) (c : α → ℝ) (hc : ∀ a ∈ A, 0 ≤ c a)
    {s : ℝ} (hs : 0 < s) :
    A.card * (1 / ((∑ a ∈ A, c a) / A.card + s)) ≤ ∑ a ∈ A, 1 / (c a + s) := by
  have hp : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  set m := (∑ a ∈ A, c a) / A.card with hm
  have hm0 : 0 ≤ m := div_nonneg (sum_nonneg hc) hp.le
  have t : ∀ a ∈ A, 1 / (m + s) - (c a - m) / (m + s) ^ 2 ≤ 1 / (c a + s) := by
    intro a ha
    have p1 : 0 < c a + s := by have := hc a ha; linarith
    have p2 : 0 < m + s := by linarith
    have : 1 / (c a + s) - (1 / (m + s) - (c a - m) / (m + s) ^ 2) =
        (c a - m) ^ 2 / ((c a + s) * (m + s) ^ 2) := by field_simp; ring
    have q : 0 ≤ (c a - m) ^ 2 / ((c a + s) * (m + s) ^ 2) := by positivity
    linarith
  have := sum_le_sum t
  have e : ∑ a ∈ A, (1 / (m + s) - (c a - m) / (m + s) ^ 2) =
      A.card * (1 / (m + s)) - (∑ a ∈ A, c a - A.card * m) / (m + s) ^ 2 := by
    simp only [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul]
    ring
  rw [e] at this
  have z : ∑ a ∈ A, c a - A.card * m = 0 := by rw [hm]; field_simp; ring
  rw [z, zero_div, sub_zero] at this
  exact this

/-- **The reduction.** A lower bound for the average overlap term implies the comparison. -/
theorem Matches.reduction {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (nc : NoComplete G) {D k : ℕ} (hD : ∀ v, cd G v ≤ D) (hk : 2 ≤ k)
    (hn : Fintype.card V ≤ 4 * D * (k - 1)) {ε : ℝ} (hε : 0 < ε)
    (hH : ε * excs G k ≤ ∑ I ∈ ind G k, ∑ v, gainAt G k I v)
    (hN : 75 * (D : ℝ) ^ 4 ≤ ε * Fintype.card V) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  have hk0 : 0 < k := by omega
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  by_cases hm : k < Fintype.card ι
  swap
  · have z : bk s (k + 1) = 0 := esym_eq_zero (by rw [card_univ]; omega)
    rw [z, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (h.bk_nonneg k)
  rcases Nat.eq_zero_or_pos (indCount G k) with h0 | ha
  · rw [h0, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (h.bk_nonneg k)
  have ha' : (0 : ℝ) < indCount G k := Nat.cast_pos.2 ha
  have hb := h.bk_pos hm.le
  have h2 := nc.two_le
  have hD0 : (0 : ℝ) < D := by
    obtain ⟨I, hI⟩ := card_pos.1 ha
    have : 0 < I.card := by rw [(mem_ind.1 hI).2]; omega
    obtain ⟨v, _⟩ := card_pos.1 this
    exact Nat.cast_pos.2 ((cd_pos v).trans_le (hD v))
  set c : Finset V → ℝ := ratio G k with hc
  -- average of the identity
  have id := sum_congr (rfl : ind G k = ind G k) fun I hI => swap_identity hk0 hI
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at id
  have e1 := priv_error hD h2 hk0
  have e2 := avl_error hD h2 hk0 (hn.trans (Nat.mul_le_mul_left _ (by omega)))
  have big : 5 / 8 * (D : ℝ) ^ 2 * indCount G k ≤ ε * excs G k := by
    have l := mul_le_mul_of_nonneg_left (nc.overlap_large hD hk hn) hε.le
    have l2 := mul_le_mul_of_nonneg_right hN ha'.le
    have p : (0 : ℝ) < 117 * D ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ p
    have q : 0 ≤ (D : ℝ) ^ 4 * indCount G k := by positivity
    nlinarith
  have F1 : ∑ I ∈ ind G k, ∑ v, fr G (c I) v ≤ indCount G k * k := by
    change ((indCount G k : ℕ) : ℝ) * k - _ = _ at id
    linarith
  -- Jensen
  set c0 := (∑ I ∈ ind G k, c I) / indCount G k with hc0
  have F2 : ∑ v, fr G c0 v ≤ k := by
    have : indCount G k * ∑ v, fr G c0 v ≤ indCount G k * k := by
      refine le_trans ?_ F1
      rw [sum_comm, mul_sum]
      exact sum_le_sum fun v _ => mean_recip (ind G k) (card_pos.1 ha) c
        (fun I _ => ratio_nonneg k I) (Nat.cast_pos.2 (cd_pos v))
    exact le_of_mul_le_mul_left this ha'
  have hc00 : 0 ≤ c0 := div_nonneg (sum_nonneg fun I _ => ratio_nonneg k I) ha'.le
  -- the benchmark
  set d := (k + 1) * bk s (k + 1) / (k * bk s k) with hd
  have hd0 : 0 ≤ d := div_nonneg (mul_nonneg (by positivity) (h.bk_nonneg _)) (by positivity)
  have F3 : (k : ℝ) ≤ ∑ v, fr G d v := by
    have := bench_point (fun j => (s j : ℝ)) univ (fun j _ => Nat.cast_pos.2 (h.pos j)) hk0
      (by rwa [card_univ]) hd0 (by
        change d * k * bk s k = (k + 1) * bk s (k + 1)
        rw [hd]; field_simp)
    refine this.trans (le_of_eq ?_)
    have := h.sum_eq (fun x => 1 / (d + x))
    unfold fr
    rw [this]
    exact sum_congr rfl fun j _ => by rw [mul_one_div]
  have F4 : d ≤ c0 := by
    by_contra hlt
    push Not at hlt
    have hne : (univ : Finset V).Nonempty := by
      obtain ⟨I, hI⟩ := card_pos.1 ha
      have : 0 < I.card := by rw [(mem_ind.1 hI).2]; omega
      obtain ⟨v, _⟩ := card_pos.1 this
      exact ⟨v, mem_univ v⟩
    have : ∑ v, fr G d v < ∑ v, fr G c0 v := sum_lt_sum_of_nonempty hne fun v _ => by
      have p : (0 : ℝ) < cd G v := Nat.cast_pos.2 (cd_pos v)
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  have F5 : ∑ I ∈ ind G k, c I = (k + 1) * indCount G (k + 1) / k := by
    rw [← avail_sum, sum_div]; rfl
  rw [hc0, F5, hd, div_div, div_le_div_iff₀ (by positivity) (by positivity)] at F4
  have p : (0 : ℝ) < (k + 1) * k := by positivity
  refine le_of_mul_le_mul_left ?_ p
  linarith

/-- **Closed degrees at most nine.** The comparison holds at every rank for a graph without
complete components on at least `5 * 10 ^ 9` vertices. -/
theorem Matches.noncomplete {ι : Type*} [Fintype ι] {s : ι → ℕ} (h : Matches G s)
    (nc : NoComplete G) (hD : ∀ v, cd G v ≤ 9) (hN : 5 * 10 ^ 9 ≤ Fintype.card V) (k : ℕ) :
    (indCount G k : ℝ) * bk s (k + 1) ≤ indCount G (k + 1) * bk s k := by
  by_cases hk : 4 * (k - 1) * 9 ≤ Fintype.card V
  · exact h.low_rank hD hk
  push Not at hk
  have hN' : (5 * 10 ^ 9 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  refine h.reduction nc hD (by omega) (by omega) (ε := 1 / 10000) (by norm_num) ?_ ?_
  · rw [excs_sel]
    refine overlap hD (by omega) fun I hI => ?_
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    unfold ratio
    rw [div_lt_iff₀ hk0]
    have h1 := card_le_univ (FreeVolume.avail G I)
    have h2 : (FreeVolume.avail G I).card < 36 * k := by omega
    exact_mod_cast h2
  · push_cast
    linarith

end FixedSize
