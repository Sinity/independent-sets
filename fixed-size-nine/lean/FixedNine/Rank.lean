import FixedNine.Route
import FixedNine.Interval

/-!
# Supply and demand

The reserves of the overlap inequality at an independent `k`-set are distributed over its
extensions. They cover the charges of `Route` as soon as the scalar inequality `Fine` holds.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Nine

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Sums over sets with an available vertex are sums over larger sets with a member. -/
theorem extend_sum (k : ℕ) (F : Finset V → V → ℝ) :
    ∑ I ∈ ind G k, ∑ y ∈ FreeVolume.avail G I, F I y =
      ∑ K ∈ ind G (k + 1), ∑ y ∈ K, F (K.erase y) y := by
  rw [sum_sigma', sum_sigma']
  have base : ∀ t ∈ (ind G k).sigma (fun I => FreeVolume.avail G I), t.2 ∉ t.1 ∧
      insert t.2 t.1 ∈ ind G (k + 1) := by
    intro t ht
    obtain ⟨a, h3⟩ := mem_sigma.1 ht
    rw [mem_avail, disjoint_left] at h3
    obtain ⟨hi, hc⟩ := mem_ind.1 a
    have hy : t.2 ∉ t.1 := fun h => h3 h (self_mem_nb G _)
    have hn : ∀ b ∈ t.1, ¬ G.Adj t.2 b := fun b hb h => h3 hb (mem_nb.2 (Or.inr h))
    refine ⟨hy, mem_ind.2 ⟨?_, by rw [card_insert_of_notMem hy, hc]⟩⟩
    intro c hc d hd
    rcases mem_insert.1 hc with rfl | hc <;> rcases mem_insert.1 hd with rfl | hd
    · exact G.irrefl
    · exact hn d hd
    · exact fun h => hn c hc h.symm
    · exact hi c hc d hd
  refine sum_bij' (fun t _ => ⟨insert t.2 t.1, t.2⟩) (fun t _ => ⟨t.1.erase t.2, t.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_sigma.2 ⟨(base t ht).2, mem_insert_self _ _⟩
  · intro t ht
    obtain ⟨a, h3⟩ := mem_sigma.1 ht
    obtain ⟨hi, hc⟩ := mem_ind.1 a
    refine mem_sigma.2 ⟨mem_ind.2 ⟨fun c hc d hd => hi c (mem_of_mem_erase hc) d
      (mem_of_mem_erase hd), by rw [card_erase_of_mem h3, hc]; rfl⟩, ?_⟩
    rw [mem_avail, disjoint_left]
    intro c hc' hcy
    obtain ⟨hne, hc'⟩ := mem_erase.1 hc'
    exact (mem_nb.1 hcy).elim hne (hi _ h3 c hc')
  · intro t ht
    exact Sigma.ext (erase_insert (base t ht).1) HEq.rfl
  · intro t ht
    exact Sigma.ext (insert_erase (mem_sigma.1 ht).2) HEq.rfl
  · intro t ht
    simp only [erase_insert (base t ht).1]

variable (G)

/-- The reserve at `z` before private losses. -/
def bra (k : ℕ) (I : Finset V) (z : V) : ℝ :=
  rho G I z / 100000 + (((sel G I z).card - 1 : ℕ) : ℝ) * (ratio G k I * sg (cd G z) (ratio G k I)) +
    ratio G k I / 15 * gainAt G k I z

/-- The reserve at `z` after private losses. -/
def net (k : ℕ) (I : Finset V) (z : V) : ℝ := bb G k I * bra G k I z -
  if Flag G I z then 2 * ratio G k I * gg (ratio G k I - 20 / k) / (k - 1) else 0

/-- One for a double hit with a selected neighbour of smaller degree. -/
def fl (I : Finset V) (z : V) : ℕ := if Flag G I z then 1 else 0

variable {G}

theorem bra_low (hD : ∀ v, cd G v ≤ 10) {k : ℕ} {I : Finset V} {z : V} (h2 : 2 ≤ (sel G I z).card)
    (hs : 0 ≤ slope (cd G z) (fl G I z) (ratio G k I) (ratio G k I)) :
    ratio G k I * slope (cd G z) (fl G I z) (ratio G k I) (ratio G k I) +
      resv (cd G z) (fl G I z) / 100000 ≤ bra G k I z := by
  have hc := ratio_nonneg (G := G) k I
  have g := gain_excess hD (k := k) h2
  set c := ratio G k I
  have hs3 : 3 ≤ cd G z := by
    have := card_le_card (sel_sub (G := G) I z)
    rw [cd_eq]; omega
  have hs3' : (3 : ℝ) ≤ cd G z := by exact_mod_cast hs3
  by_cases hf : Flag G I z
  · have he : fl G I z = 1 := ite_eq_left hf
    have hr : rho G I z = flg (cd G z) := ite_eq_left hf
    obtain ⟨h2', x, hx, hlt⟩ := hf
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ sel G I z, y ≠ x := by
      by_contra hcon
      push Not at hcon
      have : sel G I z ⊆ {x} := fun a ha => mem_singleton.2 (hcon a ha)
      have := card_le_card this
      rw [card_singleton] at this; omega
    have hsel : sel G I z = {x, y} := (eq_of_subset_of_card_le
      (insert_subset hx (singleton_subset_iff.2 hy)) (by rw [h2', card_pair hxy.symm])).symm
    have gg' : 1 / (c + 10) + 1 / (c + cd G z - 1) - 1 / (c + cd G z) ≤ gainAt G k I z := by
      have : gainAt G k I z = 1 / (c + cd G x) + 1 / (c + cd G y) - 1 / (c + cd G z) := by
        unfold gainAt
        rw [ite_eq_left h2, hsel, sum_pair hxy.symm]
      rw [this]
      have px : (0 : ℝ) < cd G x := Nat.cast_pos.2 (cd_pos x)
      have py : (0 : ℝ) < cd G y := Nat.cast_pos.2 (cd_pos y)
      have lx : (cd G x : ℝ) + 1 ≤ cd G z := by exact_mod_cast hlt
      have ly : (cd G y : ℝ) ≤ 10 := by exact_mod_cast hD y
      have a1 : 1 / (c + cd G z - 1) ≤ 1 / (c + cd G x) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have a2 : 1 / (c + 10) ≤ 1 / (c + (cd G y : ℝ)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have g'' := mul_le_mul_of_nonneg_left gg' (by linarith : 0 ≤ c / 15)
    unfold bra
    rw [he, hr, h2']
    have e1 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
    have e2 : slope (cd G z) 1 c c = sg (cd G z) c +
        1 / 15 * (1 / (c + 10) + 1 / (c + cd G z - 1) - 1 / (c + cd G z)) := by
      unfold slope sg
      rw [show (10 : ℝ) + c = c + 10 by ring, show (cd G z : ℝ) - 1 + c = c + cd G z - 1 by ring,
        show (cd G z : ℝ) + c = c + cd G z by ring]
      push_cast; ring
    have e3 : resv (cd G z) 1 = flg (cd G z) := rfl
    rw [e1, e2, e3]
    linarith
  · have he : fl G I z = 0 := ite_eq_right hf
    have hr : rho G I z = (((sel G I z).card - 1 : ℕ) : ℝ) * ord (cd G z) := ite_eq_right hf
    rw [he] at hs ⊢
    have g'' := mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ c / 15)
    have e2 : slope (cd G z) 0 c c = sg (cd G z) c +
        1 / 15 * (2 / (c + 10) - 1 / (c + cd G z)) := by
      unfold slope sg
      rw [show (10 : ℝ) + c = c + 10 by ring, show (cd G z : ℝ) + c = c + cd G z by ring]
      push_cast; ring
    have e3 : resv (cd G z) 0 = ord (cd G z) := rfl
    have hn : (1 : ℝ) ≤ ((sel G I z).card - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ _)
    have q : 0 ≤ c * slope (cd G z) 0 c c + (ord (cd G z) : ℝ) / 100000 := by positivity
    have := mul_le_mul_of_nonneg_right hn q
    unfold bra
    rw [hr, e3]
    rw [e2] at this ⊢
    linarith

theorem dm_nonneg {a k : ℕ} (hk : 100 ≤ k) (K : Finset V) (z : V) : 0 ≤ dm G a k K z := by
  have u0 := ratio_nonneg (G := G) k K
  have g0 := gg0 (G := G) 9 a k K
  have g1 := Gam_nonneg (b := 9) (a := a) (one_lt_ratio (G := G) hk (n := 1) (by omega) K)
  have g2 := Gam_nonneg (b := 10) (a := a) (one_lt_ratio (G := G) hk le_rfl K)
  norm_num at g1 g2
  have mx0 : 0 ≤ max (8 + ratio G k K) (2 * ratio G k K) := le_max_of_le_left (by linarith)
  unfold dm
  split_ifs <;> positivity

/-- One deletion. -/
theorem deletion (hD : ∀ v, cd G v ≤ 10) {a : ℕ} (ha : a ≤ 10) {k₀ k : ℕ} {L U : ℝ}
    (hf : AllFine a k₀ L U) (h0 : 100 ≤ k₀)
    (hk : k₀ ≤ k) {K : Finset V} (hK : K ∈ ind G (k + 1)) (hU : L ≤ ratio G k K ∧ ratio G k K ≤ U) {y z : V}
    (hy : y ∈ K) (h2 : 2 ≤ (sel G (K.erase y) z).card) :
    ((k : ℝ) + 1) / k ^ 2 * dm G a k K z / (k - 1) ≤
      net G k (K.erase y) z / (FreeVolume.avail G (K.erase y)).card := by
  have hk' : (100 : ℝ) ≤ k := by exact_mod_cast h0.trans hk
  have hu := ratio_nonneg (G := G) k K
  have rc := ratio_erase (k := k) hK hy
  have hp : (pc G K y : ℝ) ≤ 9 := by
    have h := pc_lt (G := G) K y
    have h' := hD y
    exact_mod_cast (by omega : pc G K y ≤ 9)
  have hp0 : (0 : ℝ) ≤ pc G K y := Nat.cast_nonneg _
  have c1 : ratio G k K < ratio G k (K.erase y) := by
    rw [rc]; have : (0 : ℝ) < (1 + pc G K y) / k := div_pos (by linarith) (by linarith)
    linarith
  have c2 : ratio G k (K.erase y) ≤ ratio G k K + 10 / k := by
    rw [rc]; have : (1 + (pc G K y : ℝ)) / k ≤ 10 / k :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hs3 : 3 ≤ cd G z := by
    have := card_le_card (sel_sub (G := G) (K.erase y) z)
    rw [cd_eq]; omega
  have he : fl G (K.erase y) z ≤ 1 := by unfold fl; split_ifs <;> omega
  obtain ⟨d1, d2⟩ := (hf _ _ hs3 (hD z) he _ hU.1 hU.2).deletion ha h0 hs3 (hD z) he hu hk c1 c2
  have b := bra_low hD h2 d1
  rw [card_avail k (by omega)]
  have keep : (sel G K z).card = 2 → sel G (K.erase y) z = sel G K z := fun h =>
    eq_of_subset_of_card_le (inter_subset_inter_right (erase_subset _ _)) (by omega)
  -- demand
  have mx0 : 0 ≤ max (8 + ratio G k K) (2 * ratio G k K) := le_max_of_le_left (by linarith)
  have g1 := Gam_nonneg (b := 9) (a := a) (one_lt_ratio (G := G) (h0.trans hk) (n := 1) (by omega) K)
  have g2 := Gam_nonneg (b := 10) (a := a) (one_lt_ratio (G := G) (h0.trans hk) le_rfl K)
  norm_num at g1 g2
  have dem : dm G a k K z ≤ ((cd G z : ℝ) - 1) * Gam 9 a (ratio G k K) +
      ratio G k K * Gam 10 a (ratio G k K - 20 / k) + (fl G (K.erase y) z : ℕ) *
        max (8 + ratio G k K) (2 * ratio G k K) * Gam 9 a (ratio G k K - 10 / k) := by
    unfold dm
    rw [Nat.cast_sub (by omega : 1 ≤ cd G z), Nat.cast_one]
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg hu g2
    · split_ifs with h
      · have : Flag G (K.erase y) z := by
          have e := keep h.1
          unfold Flag at h ⊢
          rw [e]; exact h
        have e : fl G (K.erase y) z = 1 := ite_eq_left this
        rw [e, Nat.cast_one, one_mul]
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) mx0) g1
  set u := ratio G k K
  set c := ratio G k (K.erase y) with hc
  set s := cd G z
  set e := fl G (K.erase y) z with hedef
  have c0 : 0 < c := by linarith
  have L0 := Lz_pos c0.le
  have k1 : (0 : ℝ) < k - 1 := by linarith
  have hnet : c * ((slope s e c c + resv s e / 100000 / c) / Lz c -
      2 * e * gg (c - 20 / k) / (k - 1)) ≤ net G k (K.erase y) z := by
    have b' : c * ((slope s e c c + resv s e / 100000 / c) / Lz c) ≤
        bb G k (K.erase y) * bra G k (K.erase y) z := by
      have : c * ((slope s e c c + resv s e / 100000 / c) / Lz c) =
          bb G k (K.erase y) * (c * slope s e c c + resv s e / 100000) := by
        unfold bb; rw [← hc]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left b (bb_pos _ _).le
    have p : c * (2 * e * gg (c - 20 / k) / (k - 1)) =
        if Flag G (K.erase y) z then 2 * c * gg (c - 20 / k) / (k - 1) else 0 := by
      rw [hedef]; unfold fl
      split_ifs <;> push_cast <;> ring
    unfold net
    rw [← hc, mul_sub, p]
    linarith
  set X := (slope s e c c + resv s e / 100000 / c) / Lz c
  set Y := 2 * (e : ℝ) * gg (c - 20 / k)
  set D := ((s : ℝ) - 1) * Gam 9 a u + u * Gam 10 a (u - 20 / k) +
    e * max (8 + u) (2 * u) * Gam 9 a (u - 10 / k)
  have k0 : (0 : ℝ) < k := by linarith
  calc ((k : ℝ) + 1) / k ^ 2 * dm G a k K z / (k - 1)
      ≤ ((k : ℝ) + 1) / k ^ 2 * D / (k - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left dem (by positivity)) k1.le
    _ = ((k : ℝ) + 1) / k * D / (k - 1) / k := by field_simp
    _ ≤ ((k - 1) * X - Y) / (k - 1) / k :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) k1.le) k0.le
    _ = c * (X - Y / (k - 1)) / (k * c) := by field_simp
    _ ≤ net G k (K.erase y) z / (k * c) := div_le_div_of_nonneg_right hnet (by positivity)

theorem net_nonneg (hD : ∀ v, cd G v ≤ 10) {a : ℕ} (ha : a ≤ 10) {k₀ k : ℕ} {L U : ℝ}
    (hf : AllFine a k₀ L U) (h0 : 100 ≤ k₀)
    (hk : k₀ ≤ k) (hU : ∀ K ∈ ind G (k + 1), L ≤ ratio G k K ∧ ratio G k K ≤ U)
    {I : Finset V} (hI : I ∈ ind G k) {z : V}
    (h2 : 2 ≤ (sel G I z).card) : 0 ≤ net G k I z := by
  rcases (FreeVolume.avail G I).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · have hc : ratio G k I = 0 := by unfold ratio; rw [he]; simp
    have hr := rho_low hD h2
    have : 0 ≤ rho G I z := le_trans (by positivity) hr
    have b := bb_pos (G := G) k I
    unfold net bra
    rw [hc]
    simp only [zero_mul, mul_zero, zero_div, add_zero, ite_self, sub_zero]
    positivity
  · have hy' := hy
    rw [mem_avail, disjoint_left] at hy'
    obtain ⟨hi, hc⟩ := mem_ind.1 hI
    have hyI : y ∉ I := fun h => hy' h (self_mem_nb G _)
    have hn : ∀ b ∈ I, ¬ G.Adj y b := fun b hb h => hy' hb (mem_nb.2 (Or.inr h))
    have hK : insert y I ∈ ind G (k + 1) := by
      refine mem_ind.2 ⟨?_, by rw [card_insert_of_notMem hyI, hc]⟩
      intro c hc d hd
      rcases mem_insert.1 hc with rfl | hc' <;> rcases mem_insert.1 hd with rfl | hd'
      · exact G.irrefl
      · exact hn d hd'
      · exact fun h => hn c hc' h.symm
      · exact hi c hc' d hd'
    have e : (insert y I).erase y = I := erase_insert hyI
    have d := deletion hD ha hf h0 hk hK (hU _ hK) (z := z) (mem_insert_self y I) (by rw [e]; exact h2)
    rw [e] at d
    have hk' : (100 : ℝ) ≤ k := by exact_mod_cast h0.trans hk
    have : 0 ≤ ((k : ℝ) + 1) / k ^ 2 * dm G a k (insert y I) z / (k - 1) :=
      div_nonneg (mul_nonneg (by positivity) (dm_nonneg (a := a) (h0.trans hk) _ _)) (by linarith)
    have hp : (0 : ℝ) < (FreeVolume.avail G I).card := Nat.cast_pos.2 (card_pos.2 ⟨y, hy⟩)
    exact (div_nonneg_iff.1 (this.trans d)).elim (fun h => h.1) fun h => absurd h.2 (by linarith)

/-- **Supply covers demand.** -/
theorem supply (hD : ∀ v, cd G v ≤ 10) {a : ℕ} (ha : a ≤ 10) {k₀ k : ℕ} {L U : ℝ}
    (hf : AllFine a k₀ L U) (h0 : 100 ≤ k₀)
    (hk : k₀ ≤ k) (hU : ∀ K ∈ ind G (k + 1), L ≤ ratio G k K ∧ ratio G k K ≤ U) :
    ((k : ℝ) + 1) / k ^ 2 * ∑ K ∈ ind G (k + 1),
      ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G K z).card), dm G a k K z ≤
    ∑ I ∈ ind G k, ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), net G k I z := by
  have hk' : (100 : ℝ) ≤ k := by exact_mod_cast h0.trans hk
  have k1 : (0 : ℝ) < k - 1 := by linarith
  have s1 : ∑ I ∈ ind G k, ∑ _y ∈ FreeVolume.avail G I,
      ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
        net G k I z / (FreeVolume.avail G I).card ≤
      ∑ I ∈ ind G k, ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), net G k I z := by
    refine sum_le_sum fun I hI => ?_
    have n0 : 0 ≤ ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), net G k I z :=
      sum_nonneg fun z hz => net_nonneg hD ha hf h0 hk hU hI (mem_filter.1 hz).2
    rw [sum_const, nsmul_eq_mul, ← sum_div]
    rcases Nat.eq_zero_or_pos (FreeVolume.avail G I).card with h | h
    · rw [h]; simpa using n0
    · have : ((FreeVolume.avail G I).card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      rw [mul_div_cancel₀ _ this]
  refine le_trans ?_ s1
  rw [extend_sum k (fun I _ => ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
        net G k I z / (FreeVolume.avail G I).card), mul_sum]
  refine sum_le_sum fun K hK => ?_
  calc ((k : ℝ) + 1) / k ^ 2 * ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G K z).card), dm G a k K z
      ≤ ∑ z, ∑ y ∈ K, if 2 ≤ (sel G (K.erase y) z).card then
          ((k : ℝ) + 1) / k ^ 2 * dm G a k K z / (k - 1) else 0 := by
        rw [mul_sum, sum_filter]
        refine sum_le_sum fun z _ => ?_
        have p := dm_nonneg (a := a) (h0.trans hk) (G := G) K z
        have q : 0 ≤ ((k : ℝ) + 1) / k ^ 2 * dm G a k K z / (k - 1) :=
          div_nonneg (mul_nonneg (by positivity) p) k1.le
        split_ifs with h
        · obtain ⟨T, hT, hT2⟩ := exists_subset_card_eq h
          have hsub : K \ T ⊆ K.filter (fun y => 2 ≤ (sel G (K.erase y) z).card) := by
            intro y hy
            obtain ⟨hy, hyT⟩ := mem_sdiff.1 hy
            refine mem_filter.2 ⟨hy, ?_⟩
            rw [← hT2]
            refine card_le_card fun a ha => ?_
            obtain ⟨h1, h3⟩ := mem_sel.1 (hT ha)
            exact mem_sel.2 ⟨mem_erase.2 ⟨fun e => hyT (e ▸ ha), h1⟩, h3⟩
          have hc := card_le_card hsub
          rw [card_sdiff_of_subset (hT.trans (sel_subI K z)), hT2, (mem_ind.1 hK).2] at hc
          have hc' : (k : ℝ) - 1 ≤
              ((K.filter (fun y => 2 ≤ (sel G (K.erase y) z).card)).card : ℝ) := by
            have : k ≤ (K.filter (fun y => 2 ≤ (sel G (K.erase y) z).card)).card + 1 := by omega
            have : (k : ℝ) ≤ (K.filter (fun y => 2 ≤ (sel G (K.erase y) z).card)).card + 1 := by
              exact_mod_cast this
            linarith
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc' q)
          field_simp
        · exact sum_nonneg fun y _ => by split_ifs; exacts [q, le_rfl]
    _ ≤ ∑ y ∈ K, ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G (K.erase y) z).card),
          net G k (K.erase y) z / (FreeVolume.avail G (K.erase y)).card := by
        rw [sum_comm]
        refine sum_le_sum fun y hy => ?_
        rw [← sum_filter]
        exact sum_le_sum fun z hz => deletion hD ha hf h0 hk hK (hU K hK) hy (mem_filter.1 hz).2

/-- The average of the test function. -/
theorem mean_bound (hD : ∀ v, cd G v ≤ 10) {a : ℕ} (ha : a ≤ 10) (hp : Pad G a) {k₀ k : ℕ}
    {L U : ℝ} (hf : AllFine a k₀ L U) (h0 : 100 ≤ k₀) (hk : k₀ ≤ k)
    (hU : ∀ K ∈ ind G (k + 1), L ≤ ratio G k K ∧ ratio G k K ≤ U) :
    ∑ I ∈ ind G k, ∑ v, fr G (ratio G k I) v ≤ indCount G k * k := by
  have hk0 : 0 < k := by omega
  have id := sum_congr (rfl : ind G k = ind G k) fun I hI => swap_identity hk0 hI
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at id
  have a1 := priv_cost hD (h0.trans hk)
  have a2 := free_loss hD hp hk0
  have a3 := overlap_strong hD (h0.trans hk)
  have a4 := route hD ha (h0.trans hk)
  have a5 := supply hD ha hf h0 hk hU
  have a4' := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ ((k : ℝ) + 1) / k ^ 2)
  have e : ∑ I ∈ ind G k, ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), net G k I z =
      ∑ I ∈ ind G k, bb G k I * ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), bra G k I z -
      ∑ J ∈ ind G k, ∑ x ∈ univ.filter (fun x => Flag G J x),
        2 * ratio G k J * gg (ratio G k J - 20 / k) / (k - 1) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun I _ => ?_
    unfold net
    rw [sum_sub_distrib, ← mul_sum, ← sum_filter, filter_filter]
    congr 2
    exact filter_congr fun z _ => ⟨fun h => h.2, fun h => ⟨h.1.ge, h⟩⟩
  rw [e] at a5
  unfold bra at a5
  change ((indCount G k : ℕ) : ℝ) * k - _ = _ at id
  linarith

end FixedSize.Nine
