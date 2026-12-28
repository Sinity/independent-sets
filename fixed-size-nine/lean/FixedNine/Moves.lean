import FixedNine.Transfer

/-!
# The four kinds of payments

Circuits of pair labels, circuits of triple labels, exchanges of two hits of a label for the label and
a private neighbour, and exchanges at a leaf of a triple label. Amounts are in units of `1 / 100000`.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Nine

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

def qv (I : Finset V) (x : V) : ℕ := tq (cd G x) (pc G I x)
def tv (I : Finset V) (x : V) : ℕ := tt (cd G x) (pc G I x)

/-- Triple labels. -/
def tripL (I : Finset V) : Finset V := univ.filter fun z =>
  (sel G I z).card = 3 ∧ cd G z = 4 ∧ ∀ x ∈ sel G I z, 6 ≤ cd G x

def recP (J : Finset V) (x : V) : ℕ := if (sel G J x).card = 2 ∧
  ∀ h ∈ sel G J x, 3 ≤ cd G h ∧ cd G h ≤ 6 ∧ mm (cd G h) ≤ cd G x then bq (cd G x) else 0

def recT (J : Finset V) (x : V) : ℕ := if 2 ≤ (sel G J x).card ∧
  (∀ h ∈ sel G J x, cd G h = 4) ∧ 6 ≤ cd G x then bt (cd G x) else 0

variable {G}

theorem mem_tripL {I : Finset V} {z : V} : z ∈ tripL G I ↔
    (sel G I z).card = 3 ∧ cd G z = 4 ∧ ∀ x ∈ sel G I z, 6 ≤ cd G x := by simp [tripL]

theorem trip_sel {I : Finset V} {z : V} (hz : z ∈ tripL G I) : sel G I z = nbo G z := by
  obtain ⟨h1, h2, _⟩ := mem_tripL.1 hz
  refine eq_of_subset_of_card_le (sel_sub I z) ?_
  have := cd_eq (G := G) z
  omega

theorem pc_lt (I : Finset V) (x : V) : pc G I x + 1 ≤ cd G x := by
  rw [cd_eq]
  exact Nat.succ_le_succ (card_le_card fun y hy => mem_nbo.2 (priv_adj hy).2.symm)

theorem pc_lt' {I : Finset V} {x z : V} (hx : x ∈ sel G I z)
    (h2 : 2 ≤ (sel G I z).card) : pc G I x + 2 ≤ cd G x := by
  rw [cd_eq]
  have h1 : insert z (priv G I x) ⊆ nbo G x := by
    refine insert_subset (mem_nbo.2 (mem_sel.1 hx).2.symm) fun y hy => mem_nbo.2 (priv_adj hy).2.symm
  have h3 : z ∉ priv G I x := fun h => by rw [mem_priv.1 h, card_singleton] at h2; omega
  have := card_le_card h1
  rw [card_insert_of_notMem h3] at this
  unfold pc; omega

theorem table_le {i p : ℕ} (hi : i ≤ 10) (hp : p ≤ 10) :
    tq i p ≤ bq i ∧ tt i p ≤ bt i ∧ bq i ≤ 21429 ∧ bt i ≤ 3750 :=
  table_bounds i (mem_range.2 (by omega)) p (mem_range.2 (by omega))

section

variable (hD : ∀ v, cd G v ≤ 10) {k : ℕ} (hk : 100 ≤ k)
include hD

theorem val_le {I : Finset V} (x : V) :
    qv G I x ≤ bq (cd G x) ∧ tv G I x ≤ bt (cd G x) ∧ qv G I x ≤ 21429 ∧ tv G I x ≤ 3750 := by
  have hp : pc G I x ≤ 10 := by
    have : pc G I x ≤ (nbo G x).card := card_le_card fun y hy => mem_nbo.2 (priv_adj hy).2.symm
    have := cd_eq (G := G) x
    have := hD x
    omega
  have := table_le (hD x) hp
  unfold qv tv; omega

theorem recP_le (J : Finset V) (x : V) : recP G J x ≤ 21429 := by
  unfold recP; split_ifs
  · exact (table_le (hD x) (Nat.zero_le _)).2.2.1
  · omega

theorem recT_le (J : Finset V) (x : V) : recT G J x ≤ 3750 := by
  unfold recT; split_ifs
  · exact (table_le (hD x) (Nat.zero_le _)).2.2.2
  · omega

omit hD in
theorem exch_lost {I C : Finset V} (hC : IsCircuit (sel G I) C)
    (h2 : ∀ z ∈ C, 2 ≤ (sel G I z).card) : (I \ exch G I C).card ≤ C.card := by
  rw [← hC.card_cover h2]
  apply card_le_card
  intro a ha
  obtain ⟨ha, hn⟩ := mem_sdiff.1 ha
  by_contra h
  exact hn (mem_union_left _ (mem_sdiff.2 ⟨ha, h⟩))

omit hD in
theorem circ_card {I C : Finset V} (hI : I ∈ ind G k) (hC : IsCircuit (sel G I) C)
    (h2 : ∀ z ∈ C, 2 ≤ (sel G I z).card) : C.card ≤ k := by
  rw [← hC.card_cover h2, ← (mem_ind.1 hI).2]
  exact card_le_card (cover_sub I C)

theorem circ_cycle {I S C : Finset V} (hI : I ∈ ind G k) (hS : S ⊆ pairL G I)
    (hC : C ∈ freeCircuits (sel G I) G.Adj S) :
    Cycle (nbo G) (exch G I C) (opts G (exch G I C)) (cover (sel G I) C) C := by
  obtain ⟨hCS, hCc, hCf⟩ := mem_freeCircuits.1 hC
  have h2 : ∀ z ∈ C, (sel G I z).card = 2 := fun z hz => pair_card hS (hCS hz)
  have h2' : ∀ z ∈ C, 2 ≤ (sel G I z).card := fun z hz => (h2 z hz).ge
  refine ⟨exch_config hI hCc hCf h2' _ fun z hz => sel_opts hI hD hS hCS hz, fun z hz => ?_,
    fun a ha => ?_, hCc.card_cover h2', fun P hP => ?_⟩
  · rw [cover_inter hz, h2 z hz]
  · rw [← hCc.mult_eq_two h2' h2 ha]
    congr 1
    refine filter_congr fun z hz => ?_
    rw [mem_sel, mem_nbo]
    exact ⟨fun h => ⟨cover_sub I C ha, h⟩, fun h => h.2⟩
  · have e : (P.biUnion fun z => cover (sel G I) C ∩ nbo G z) = cover (sel G I) P :=
      biUnion_congr rfl fun z hz => cover_inter (hP hz)
    rw [e]
    rcases P.eq_empty_or_nonempty with rfl | hn
    · simp
    rcases eq_or_ssubset_of_subset hP with rfl | h
    · exact (hCc.card_cover h2').ge
    · exact (hCc.2.2 P h hn).le

include hk

/-- Payments along circuits of pair labels. -/
theorem pairs_pay : ∑ I ∈ ind G k, bb G k I *
      (∑ z ∈ pairL G I, (pw G I z : ℝ) / 1000 * low G 21429 (qv G I) I z - ∑ x ∈ I, (qv G I x : ℝ)) ≤
    ∑ J ∈ ind G k, ∑ x, recP G J x * (551 / 1000 * bb G k J) := by
  refine layers k 21429 (pairL G) (fun I z => (pw G I z : ℝ) / 1000) (qv G)
    (fun I x => (val_le hD x).2.2.1) _ (fun I => (bb_pos k I).le) (fun J _ => 551 / 1000 * bb G k J)
    (recP G) (recP_le hD) fun a => ?_
  have sub (I : Finset V) : (pairL G I).filter (fun z => ∀ x ∈ sel G I z, a < qv G I x) ⊆
    pairL G I := filter_subset _ _
  refine cycle_transfer k (fun I => (pairL G I).filter (fun z => ∀ x ∈ sel G I z, a < qv G I x))
    (fun I z => (pw G I z : ℝ) / 1000) (cwJ G) (bb G k)
    (fun J x => if a < recP G J x then 551 / 1000 * bb G k J else 0) ?_ (fun _ _ => Real.sqrt_nonneg _)
    ?_ ?_ (fun I => (bb_pos k I).le) ?_ ?_
  · intro I hI z hz
    exact ⟨pair_notMem hI (sub I) hz, (pair_card (sub I) hz).ge⟩
  · intro I hI
    refine (pair_count hI hD (sub I)).trans (le_of_eq (sum_congr rfl fun C _ => ?_))
    rw [cwJ_eq]
  · intro J x F hF
    refine decode_two (N := nbo G) J (opts G J) F x ?_ (cwJ G J) ?_
    · intro p hp
      obtain ⟨I, hI, C, hC, hJ, hx, rfl⟩ := hF p hp
      refine ⟨?_, hx⟩
      rw [← hJ]
      exact circ_cycle hD hI (sub I) hC
    · intro p _
      refine le_of_eq (Real.sq_sqrt ?_)
      exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  · intro J x
    have := bb_pos (G := G) k J
    split_ifs <;> positivity
  · intro I hI C hC x hx
    obtain ⟨hCS, hCc, hCf⟩ := mem_freeCircuits.1 hC
    have h2 : ∀ z ∈ C, (sel G I z).card = 2 := fun z hz => pair_card (sub I) (hCS hz)
    have h2' : ∀ z ∈ C, 2 ≤ (sel G I z).card := fun z hz => (h2 z hz).ge
    have hcond : a < recP G (exch G I C) x := by
      unfold recP
      rw [ite_eq_left]
      · obtain ⟨z, hz, hxz⟩ := mem_cover.1 hx
        exact ((mem_filter.1 (hCS hz)).2 x hxz).trans_le (val_le hD x).1
      · refine ⟨by rw [sel_exch hI hx]; exact hCc.mult_eq_two h2' h2 hx, fun h hh => ?_⟩
        have h3 := out_cd hI hD (sub I) hCS hx h hh
        refine ⟨h3.1, h3.2, ?_⟩
        rw [sel_exch hI hx] at hh
        obtain ⟨hh, hxh⟩ := mem_filter.1 hh
        exact (mem_pairL.1 (sub I (hCS hh))).2 x hxh
    rw [ite_eq_left hcond]
    exact bb_share hD hk (exch_lost hCc h2') (hCc.two_le h2') (circ_card hI hCc h2')

/-- Payments along circuits of triple labels. -/
theorem trips_pay : ∑ I ∈ ind G k, bb G k I *
      (∑ z ∈ tripL G I, (1 : ℝ) * low G 3750 (tv G I) I z - ∑ x ∈ I, (tv G I x : ℝ)) ≤
    ∑ J ∈ ind G k, ∑ x, recT G J x * (551 / 1000 * bb G k J) := by
  refine layers k 3750 (tripL G) (fun _ _ => 1) (tv G)
    (fun I x => (val_le hD x).2.2.2) _ (fun I => (bb_pos k I).le) (fun J _ => 551 / 1000 * bb G k J)
    (recT G) (recT_le hD) fun a => ?_
  have sub {I : Finset V} {z : V} (hz : z ∈ (tripL G I).filter
      (fun z => ∀ x ∈ sel G I z, a < tv G I x)) : z ∈ tripL G I := (mem_filter.1 hz).1
  have nm {I : Finset V} (hI : I ∈ ind G k) {z : V} (hz : z ∈ tripL G I) : z ∉ I :=
    notMem_of_sel hI (card_pos.1 (by rw [(mem_tripL.1 hz).1]; omega))
  refine circuit_transfer k (fun I => (tripL G I).filter (fun z => ∀ x ∈ sel G I z, a < tv G I x))
    (fun _ => 1) (fun z => {nbo G z}) (bb G k)
    (fun J x => if a < recT G J x then 551 / 1000 * bb G k J else 0) ?_ (fun _ => zero_le_one)
    ?_ ?_ ?_ (fun I => (bb_pos k I).le) ?_ ?_
  · intro I hI z hz
    exact ⟨nm hI (sub hz), by rw [(mem_tripL.1 (sub hz)).1]; omega⟩
  · intro I hI z hz
    have : ((tripL G I).filter (fun z => ∀ x ∈ sel G I z, a < tv G I x)).filter (G.Adj z) = ∅ := by
      refine filter_eq_empty_iff.2 fun y hy h => nm hI (sub hy) ?_
      have : y ∈ sel G I z := by rw [trip_sel (sub hz)]; exact mem_nbo.2 h
      exact (mem_sel.1 this).1
    rw [this]; simp
  · intro I _ z hz
    rw [trip_sel (sub hz)]; exact mem_singleton_self _
  · intro z a _
    have := card_filter_le ({nbo G z} : Finset (Finset V)) (fun T => a ∈ T)
    rw [card_singleton] at this
    rw [one_mul]
    exact_mod_cast this
  · intro J x
    have := bb_pos (G := G) k J
    split_ifs <;> positivity
  · intro I hI C hC x hx
    obtain ⟨hCS, hCc, hCf⟩ := mem_freeCircuits.1 hC
    have h2' : ∀ z ∈ C, 2 ≤ (sel G I z).card := fun z hz => by
      rw [(mem_tripL.1 (sub (hCS hz))).1]; omega
    have hcond : a < recT G (exch G I C) x := by
      obtain ⟨z, hz, hxz⟩ := mem_cover.1 hx
      unfold recT
      rw [ite_eq_left]
      · exact ((mem_filter.1 (hCS hz)).2 x hxz).trans_le (val_le hD x).2.1
      · rw [sel_exch hI hx]
        refine ⟨hCc.two_le_mult h2' hx, fun h hh => ?_, (mem_tripL.1 (sub (hCS hz))).2.2 x hxz⟩
        exact (mem_tripL.1 (sub (hCS (mem_filter.1 hh).1))).2.1
    rw [ite_eq_left hcond]
    exact bb_share hD hk (exch_lost hCc h2') (hCc.two_le h2') (circ_card hI hCc h2')

/-! ### Exchanges at one label -/

/-- Exchange both hits of a label for the label and a private neighbour. -/
theorem switch_pay :
    ∑ I ∈ ind G k, ∑ z ∈ univ.filter (fun z => (sel G I z).card = 2), ∑ x ∈ sel G I z,
      ∑ _v ∈ priv G I x \ nbo G z, bb G k I * tr (cd G x) (cd G z) ≤
    ∑ J ∈ ind G k, ∑ x ∈ univ.filter (fun x => (sel G J x).card = 2), ∑ z ∈ sel G J x,
      ((cd G z - 2 : ℕ) : ℝ) * (1102 / 1000 * bb G k J * tr (cd G x) (cd G z)) := by
  set K : Finset (Σ _ : Finset V, Σ _ : V, Σ _ : V, V) := (ind G k).sigma fun I =>
    (univ.filter (fun z => (sel G I z).card = 2)).sigma fun z =>
      (sel G I z).sigma fun x => priv G I x \ nbo G z with hK
  set R : Finset (Σ _ : Finset V, Σ _ : V, V) := (ind G k).sigma fun J =>
    (univ.filter (fun x => (sel G J x).card = 2)).sigma fun x => sel G J x with hR
  let key : (Σ _ : Finset V, Σ _ : V, Σ _ : V, V) → (Σ _ : Finset V, Σ _ : V, V) := fun q =>
    ⟨repl q.1 (sel G q.1 q.2.1) {q.2.1, q.2.2.2}, q.2.2.1, q.2.1⟩
  have fact : ∀ q ∈ K, q.1 ∈ ind G k ∧ (sel G q.1 q.2.1).card = 2 ∧ q.2.2.1 ∈ sel G q.1 q.2.1 ∧
      sel G q.1 q.2.2.2 = {q.2.2.1} ∧ ¬ G.Adj q.2.1 q.2.2.2 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    obtain ⟨h2, h3⟩ := mem_sigma.1 h2
    obtain ⟨h3, h4⟩ := mem_sigma.1 h3
    obtain ⟨h4, h5⟩ := mem_sdiff.1 h4
    exact ⟨h1, (mem_filter.1 h2).2, h3, mem_priv.1 h4, fun h => h5 (mem_nbo.2 h)⟩
  have more : ∀ q ∈ K, q.2.1 ≠ q.2.2.2 ∧ (∀ w ∈ ({q.2.1, q.2.2.2} : Finset V), w ∉ q.1) ∧
      repl q.1 (sel G q.1 q.2.1) {q.2.1, q.2.2.2} ∈ ind G k ∧
      sel G (repl q.1 (sel G q.1 q.2.1) {q.2.1, q.2.2.2}) q.2.2.1 = {q.2.1, q.2.2.2} := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := fact q hq
    have hne : q.2.1 ≠ q.2.2.2 := fun e => by rw [← e] at h4; rw [h4, card_singleton] at h2; omega
    have hout : ∀ w ∈ ({q.2.1, q.2.2.2} : Finset V), w ∉ q.1 := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact notMem_of_sel h1 ⟨_, h3⟩
      · rw [mem_singleton.1 hw]
        exact notMem_of_sel h1 (by rw [h4]; exact singleton_nonempty _)
    refine ⟨hne, hout, repl_mem h1 (sel_subI _ _) hout ?_ ?_ (by rw [card_pair hne, h2]), ?_⟩
    · intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact Subset.rfl
      · rw [mem_singleton.1 hw, h4]; exact singleton_subset_iff.2 h3
    · intro a ha b hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl
      · exact h5
      · exact fun h => h5 h.symm
      · exact G.irrefl
    · rw [sel_repl h1 (mem_sel.1 h3).1]
      refine filter_true_of_mem fun w hw => ?_
      rcases mem_insert.1 hw with rfl | hw
      · exact (mem_sel.1 h3).2.symm
      · rw [mem_singleton.1 hw]
        exact (mem_sel.1 (by rw [h4]; simp : q.2.2.1 ∈ sel G q.1 q.2.2.2)).2.symm
  have main := charge K R key ?_ (fun q => bb G k q.1 * tr (cd G q.2.2.1) (cd G q.2.1))
    (fun r => cd G r.2.2 - 2) (fun r => 1102 / 1000 * bb G k r.1 * tr (cd G r.2.1) (cd G r.2.2))
    ?_ ?_ ?_
  · rw [hK, hR] at main
    simpa only [sum_sigma] using main
  · intro q hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := fact q hq
    obtain ⟨m1, m2, m3, m4⟩ := more q hq
    refine mem_sigma.2 ⟨m3, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩⟩
    · change (sel G _ q.2.2.1).card = 2
      rw [m4, card_pair m1]
    · change q.2.1 ∈ sel G _ q.2.2.1
      rw [m4]; simp
  · intro r _
    have := bb_pos (G := G) k r.1
    positivity
  · intro q hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := fact q hq
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine bb_le_small hD hk (n := 2) ?_ (by norm_num [Lz])
    rw [← h2]
    exact card_le_card repl_lost
  · intro r hr Q hQ hQr
    have hz : r.2.1 ∈ nbo G r.2.2 := by
      have := (mem_sigma.1 (mem_sigma.1 hr).2).2
      exact mem_nbo.2 (mem_sel.1 this).2.symm
    have hc := card_pairs hz
    have e := cd_eq (G := G) r.2.2
    refine le_trans ?_ (hc.trans (by omega))
    apply card_le_card_of_injOn (fun q => sel G q.1 q.2.1)
    · intro q hq
      obtain rfl := hQr q hq
      obtain ⟨h1, h2, h3, h4, h5⟩ := fact q (hQ hq)
      exact mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨sel_sub _ _, h2⟩, h3⟩)
    · intro q hq q' hq' heq
      obtain ⟨m1, m2, m3, m4⟩ := more q (hQ hq)
      obtain ⟨m1', m2', m3', m4'⟩ := more q' (hQ hq')
      have kk : key q = key q' := (hQr q hq).trans (hQr q' hq').symm
      obtain ⟨I, z, x, v⟩ := q
      obtain ⟨I', z', x', v'⟩ := q'
      simp only [key, Sigma.mk.injEq, heq_eq_eq] at kk heq m1 m2 m4 m1' m2' m4'
      obtain ⟨k1, rfl, rfl⟩ := kk
      rw [k1, m4'] at m4
      have hv : v = v' := by
        have : v ∈ ({z, v'} : Finset V) := by rw [m4]; simp
        rcases mem_insert.1 this with h | h
        · exact absurd h.symm m1
        · exact mem_singleton.1 h
      subst hv
      have u := repl_undo (U := sel G I z) (W := {z, v}) (sel_subI _ _) m2
      have u' := repl_undo (U := sel G I' z) (W := {z, v}) (sel_subI _ _) m2'
      rw [k1, heq, u'] at u
      subst u
      rfl

/-- The leaf hits of a triple label. -/
def leaf (I : Finset V) (z : V) : Finset V := (sel G I z).filter fun u => cd G u = 10 ∧ pc G I u = 8

def Cl (I : Finset V) (u : V) : Prop := ∀ v ∈ priv G I u, ∀ w ∈ priv G I u, v ≠ w → G.Adj v w

def recL (J : Finset V) (u : V) : Prop :=
  (sel G J u).card = 3 ∧ cd G u = 10 ∧ ∃ h ∈ sel G J u, cd G h = 4

/-- Two nonadjacent private neighbours at a leaf. -/
theorem leaf_pay :
    ∑ I ∈ ind G k, ∑ z ∈ tripL G I, ∑ _u ∈ (leaf (G := G) I z).filter (fun u => ¬ Cl (G := G) I u),
      bb G k I * 1200 ≤
    ∑ J ∈ ind G k, ∑ _u ∈ univ.filter (fun u => recL (G := G) J u),
      ((3 : ℕ) : ℝ) * (116 / 100 * bb G k J * 1200) := by
  have ex : ∀ I u, ∃ v w, ¬ Cl (G := G) I u →
      v ∈ priv G I u ∧ w ∈ priv G I u ∧ v ≠ w ∧ ¬ G.Adj v w := by
    intro I u
    by_cases h : Cl (G := G) I u
    · exact ⟨u, u, fun h' => absurd h h'⟩
    · have h' := h
      unfold Cl at h'
      push Not at h'
      obtain ⟨v, hv, w, hw, h1, h2⟩ := h'
      exact ⟨v, w, fun _ => ⟨hv, hw, h1, h2⟩⟩
  choose v w hvw using ex
  set K : Finset (Σ _ : Finset V, Σ _ : V, V) := (ind G k).sigma fun I =>
    (tripL G I).sigma fun z => (leaf (G := G) I z).filter (fun u => ¬ Cl (G := G) I u) with hK
  set R : Finset (Σ _ : Finset V, V) := (ind G k).sigma fun J =>
    univ.filter (fun u => recL (G := G) J u) with hR
  let out : (Σ _ : Finset V, Σ _ : V, V) → Finset V := fun q =>
    {q.2.1, v q.1 q.2.2, w q.1 q.2.2}
  let key : (Σ _ : Finset V, Σ _ : V, V) → (Σ _ : Finset V, V) := fun q =>
    ⟨repl q.1 (sel G q.1 q.2.1) (out q), q.2.2⟩
  have fact : ∀ q ∈ K, q.1 ∈ ind G k ∧ q.2.1 ∈ tripL G q.1 ∧ q.2.2 ∈ sel G q.1 q.2.1 ∧
      cd G q.2.2 = 10 ∧ sel G q.1 (v q.1 q.2.2) = {q.2.2} ∧ sel G q.1 (w q.1 q.2.2) = {q.2.2} ∧
      v q.1 q.2.2 ≠ w q.1 q.2.2 ∧ ¬ G.Adj (v q.1 q.2.2) (w q.1 q.2.2) := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    obtain ⟨h2, h3⟩ := mem_sigma.1 h2
    obtain ⟨h3, h4⟩ := mem_filter.1 h3
    obtain ⟨h3, h5, _⟩ := mem_filter.1 h3
    obtain ⟨a, b, c, d⟩ := hvw _ _ h4
    exact ⟨h1, h2, h3, h5, mem_priv.1 a, mem_priv.1 b, c, d⟩
  have more : ∀ q ∈ K, (∀ a ∈ out q, a ∉ q.1) ∧ (out q).card = 3 ∧
      repl q.1 (sel G q.1 q.2.1) (out q) ∈ ind G k ∧
      sel G (repl q.1 (sel G q.1 q.2.1) (out q)) q.2.2 = out q := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fact q hq
    have h23 := (mem_tripL.1 h2).1
    have hz (a : V) (ha : sel G q.1 a = {q.2.2}) : q.2.1 ≠ a ∧ ¬ G.Adj q.2.1 a ∧ a ∉ q.1 := by
      have ha' : a ∉ q.1 := notMem_of_sel h1 (by rw [ha]; exact singleton_nonempty _)
      refine ⟨fun e => ?_, fun h => ?_, ha'⟩
      · rw [← e] at ha; rw [ha, card_singleton] at h23; omega
      · have : a ∈ sel G q.1 q.2.1 := by rw [trip_sel h2]; exact mem_nbo.2 h
        exact ha' (mem_sel.1 this).1
    obtain ⟨v1, v2, v3⟩ := hz _ h5
    obtain ⟨w1, w2, w3⟩ := hz _ h6
    have hout : ∀ a ∈ out q, a ∉ q.1 := by
      intro a ha
      simp only [out, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact notMem_of_sel h1 ⟨_, h3⟩
      · exact v3
      · exact w3
    have hcard : (out q).card = 3 := card_eq_three.2 ⟨_, _, _, v1, w1, h7, rfl⟩
    refine ⟨hout, hcard, repl_mem h1 (sel_subI _ _) hout ?_ ?_ (by rw [hcard, h23]), ?_⟩
    · intro a ha
      simp only [out, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Subset.rfl
      · rw [h5]; exact singleton_subset_iff.2 h3
      · rw [h6]; exact singleton_subset_iff.2 h3
    · intro a ha b hb
      simp only [out, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact G.irrefl
      · exact v2
      · exact w2
      · exact fun h => v2 h.symm
      · exact G.irrefl
      · exact h8
      · exact fun h => w2 h.symm
      · exact fun h => h8 h.symm
      · exact G.irrefl
    · rw [sel_repl h1 (mem_sel.1 h3).1]
      refine filter_true_of_mem fun a ha => ?_
      simp only [out, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact (mem_sel.1 h3).2.symm
      · exact (mem_sel.1 (by rw [h5]; simp : q.2.2 ∈ sel G q.1 (v q.1 q.2.2))).2.symm
      · exact (mem_sel.1 (by rw [h6]; simp : q.2.2 ∈ sel G q.1 (w q.1 q.2.2))).2.symm
  have main := charge K R key ?_ (fun q => bb G k q.1 * 1200)
    (fun _ => 3) (fun r => 116 / 100 * bb G k r.1 * 1200) ?_ ?_ ?_
  · rw [hK, hR] at main
    simpa only [sum_sigma] using main
  · intro q hq
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fact q hq
    obtain ⟨m1, m2, m3, m4⟩ := more q hq
    refine mem_sigma.2 ⟨m3, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    change recL _ q.2.2
    refine ⟨by rw [m4, m2], h4, q.2.1, ?_, (mem_tripL.1 h2).2.1⟩
    rw [m4]; simp [out]
  · intro r _
    have := bb_pos (G := G) k r.1
    positivity
  · intro q hq
    obtain ⟨h1, h2, _⟩ := fact q hq
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    refine bb_le_small hD hk (n := 3) ?_ (by norm_num [Lz])
    rw [← (mem_tripL.1 h2).1]
    exact card_le_card repl_lost
  · intro r hr Q hQ hQr
    have h3 : (sel G r.1 r.2).card = 3 := (mem_filter.1 (mem_sigma.1 hr).2).2.1
    rw [← h3]
    apply card_le_card_of_injOn (fun q => q.2.1)
    · intro q hq
      obtain rfl := hQr q hq
      change q.2.1 ∈ sel G _ q.2.2
      rw [(more q (hQ hq)).2.2.2]; simp [out]
    · intro q hq q' hq' heq
      obtain ⟨m1, m2, m3, m4⟩ := more q (hQ hq)
      obtain ⟨m1', m2', m3', m4'⟩ := more q' (hQ hq')
      have t := (fact q (hQ hq)).2.1
      have t' := (fact q' (hQ hq')).2.1
      have kk : key q = key q' := (hQr q hq).trans (hQr q' hq').symm
      simp only [key, Sigma.mk.injEq, heq_eq_eq] at kk heq
      obtain ⟨k1, k2⟩ := kk
      have ho : out q = out q' := by rw [← m4, ← m4', k1, k2]
      have hs : sel G q.1 q.2.1 = sel G q'.1 q'.2.1 := by rw [trip_sel t, trip_sel t', heq]
      have u := repl_undo (sel_subI (G := G) q.1 q.2.1) m1
      rw [k1, ho, hs, repl_undo (sel_subI (G := G) q'.1 q'.2.1) m1'] at u
      obtain ⟨I, z, x⟩ := q
      obtain ⟨I', z', x'⟩ := q'
      simp only at u heq k2
      subst u; subst heq; subst k2; rfl

omit hk in
/-- The private neighbours at a leaf form a clique. -/
theorem clique_pay :
    ∑ I ∈ ind G k, ∑ z ∈ tripL G I, ∑ _u ∈ (leaf (G := G) I z).filter (fun u => Cl (G := G) I u),
      bb G k I * 1200 ≤
    ∑ J ∈ ind G k, ∑ _z ∈ univ.filter (fun z => z ∈ pairL G J ∧ Special G J z),
      ((1 : ℕ) : ℝ) * (bb G k J * 1200) := by
  have ex : ∀ I u, ∃ v, (priv G I u).Nonempty → v ∈ priv G I u := by
    intro I u
    by_cases h : (priv G I u).Nonempty
    · exact ⟨_, fun _ => h.choose_spec⟩
    · exact ⟨u, fun h' => absurd h' h⟩
  choose v hv using ex
  set K : Finset (Σ _ : Finset V, Σ _ : V, V) := (ind G k).sigma fun I =>
    (tripL G I).sigma fun z => (leaf (G := G) I z).filter (fun u => Cl (G := G) I u) with hK
  set R : Finset (Σ _ : Finset V, V) := (ind G k).sigma fun J =>
    univ.filter (fun z => z ∈ pairL G J ∧ Special G J z) with hR
  let key : (Σ _ : Finset V, Σ _ : V, V) → (Σ _ : Finset V, V) := fun q =>
    ⟨repl q.1 {q.2.2} {v q.1 q.2.2}, q.2.1⟩
  have fact : ∀ q ∈ K, q.1 ∈ ind G k ∧ q.2.1 ∈ tripL G q.1 ∧ q.2.2 ∈ sel G q.1 q.2.1 ∧
      cd G q.2.2 = 10 ∧ pc G q.1 q.2.2 = 8 ∧ Cl (G := G) q.1 q.2.2 ∧
      sel G q.1 (v q.1 q.2.2) = {q.2.2} := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sigma.1 hq
    obtain ⟨h2, h3⟩ := mem_sigma.1 h2
    obtain ⟨h3, h4⟩ := mem_filter.1 h3
    obtain ⟨h3, h5, h6⟩ := mem_filter.1 h3
    refine ⟨h1, h2, h3, h5, h6, h4, mem_priv.1 (hv _ _ (card_pos.1 ?_))⟩
    change 0 < pc G q.1 q.2.2
    omega
  -- neighbours of the leaf
  have nbrs : ∀ q ∈ K, ∀ a, G.Adj q.2.2 a → a = q.2.1 ∨ a ∈ priv G q.1 q.2.2 := by
    intro q hq a ha
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fact q hq
    have hz : q.2.1 ∉ priv G q.1 q.2.2 := fun h => by
      have := (mem_tripL.1 h2).1
      rw [mem_priv.1 h, card_singleton] at this; omega
    have hsub : insert q.2.1 (priv G q.1 q.2.2) ⊆ nbo G q.2.2 :=
      insert_subset (mem_nbo.2 (mem_sel.1 h3).2.symm) fun y hy => mem_nbo.2 (priv_adj hy).2.symm
    have : insert q.2.1 (priv G q.1 q.2.2) = nbo G q.2.2 := by
      refine eq_of_subset_of_card_le hsub ?_
      rw [card_insert_of_notMem hz]
      have := cd_eq (G := G) q.2.2
      change _ ≤ pc G q.1 q.2.2 + 1
      omega
    have ha' := mem_nbo.2 ha
    rw [← this] at ha'
    exact mem_insert.1 ha'
  have more : ∀ q ∈ K, (∀ a ∈ ({v q.1 q.2.2} : Finset V), a ∉ q.1) ∧ {q.2.2} ⊆ q.1 ∧
      repl q.1 {q.2.2} {v q.1 q.2.2} ∈ ind G k ∧
      sel G (repl q.1 {q.2.2} {v q.1 q.2.2}) q.2.2 = {v q.1 q.2.2} ∧
      sel G (repl q.1 {q.2.2} {v q.1 q.2.2}) q.2.1 = sel G q.1 q.2.1 \ {q.2.2} ∧
      spare G (repl q.1 {q.2.2} {v q.1 q.2.2}) q.2.1 = {q.2.2} ∧
      G.Adj q.2.2 (v q.1 q.2.2) := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fact q hq
    have hu : q.2.2 ∈ q.1 := (mem_sel.1 h3).1
    have hvI : v q.1 q.2.2 ∉ q.1 := notMem_of_sel h1 (by rw [h7]; exact singleton_nonempty _)
    have hadj : G.Adj q.2.2 (v q.1 q.2.2) :=
      (mem_sel.1 (by rw [h7]; simp : q.2.2 ∈ sel G q.1 (v q.1 q.2.2))).2.symm
    have hzv : ¬ G.Adj q.2.1 (v q.1 q.2.2) := fun h => by
      have : v q.1 q.2.2 ∈ sel G q.1 q.2.1 := by rw [trip_sel h2]; exact mem_nbo.2 h
      exact hvI (mem_sel.1 this).1
    have hout : ∀ a ∈ ({v q.1 q.2.2} : Finset V), a ∉ q.1 := fun a ha => by
      rw [mem_singleton.1 ha]; exact hvI
    have hs : sel G (repl q.1 {q.2.2} {v q.1 q.2.2}) q.2.1 = sel G q.1 q.2.1 \ {q.2.2} := by
      ext a
      simp only [mem_sel, repl, mem_union, mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨h | rfl, h'⟩
        · exact ⟨⟨h.1, h'⟩, h.2⟩
        · exact absurd h' hzv
      · rintro ⟨⟨h, h'⟩, h''⟩
        exact ⟨Or.inl ⟨h, h''⟩, h'⟩
    refine ⟨hout, singleton_subset_iff.2 hu, repl_mem h1 (singleton_subset_iff.2 hu) hout ?_ ?_
      (by simp), ?_, hs, ?_, hadj⟩
    · intro a ha; rw [mem_singleton.1 ha, h7]
    · intro a ha b hb; rw [mem_singleton.1 ha, mem_singleton.1 hb]; exact G.irrefl
    · rw [sel_repl h1 hu]
      exact filter_true_of_mem fun a ha => by rw [mem_singleton.1 ha]; exact hadj
    · rw [spare, hs, ← trip_sel h2, sdiff_sdiff_right_self]
      exact inter_eq_right.2 (singleton_subset_iff.2 h3)
  have main := charge K R key ?_ (fun q => bb G k q.1 * 1200)
    (fun _ => 1) (fun r => bb G k r.1 * 1200) ?_ ?_ ?_
  · rw [hK, hR] at main
    simpa only [sum_sigma] using main
  · intro q hq
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fact q hq
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := more q hq
    obtain ⟨t1, t2, t3⟩ := mem_tripL.1 h2
    have c2 : (sel G q.1 q.2.1 \ {q.2.2}).card = 2 := by
      rw [card_sdiff_of_subset (singleton_subset_iff.2 h3), t1, card_singleton]
    refine mem_sigma.2 ⟨m3, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩⟩
    · change q.2.1 ∈ pairL G (repl q.1 {q.2.2} {v q.1 q.2.2})
      rw [mem_pairL, m5, t2]
      exact ⟨c2, fun x hx => t3 x (mem_sdiff.1 hx).1⟩
    · change Special G (repl q.1 {q.2.2} {v q.1 q.2.2}) q.2.1
      -- the neighbours of `v`
      have hp : priv G q.1 q.2.2 \ {v q.1 q.2.2} ⊆ nbo G (v q.1 q.2.2) := fun a ha => by
        obtain ⟨ha, hn⟩ := mem_sdiff.1 ha
        exact mem_nbo.2 (h6 _ (mem_priv.2 h7) a ha fun e => hn (mem_singleton.2 e.symm))
      have hvm : v q.1 q.2.2 ∈ priv G q.1 q.2.2 := mem_priv.2 h7
      have hu' : q.2.2 ∉ priv G q.1 q.2.2 \ {v q.1 q.2.2} := fun h => by
        have := mem_priv.1 (mem_sdiff.1 h).1
        rw [sel_empty_of_mem h1 (mem_sel.1 h3).1] at this
        exact (singleton_nonempty q.2.2).ne_empty this.symm
      have c8 : (insert q.2.2 (priv G q.1 q.2.2 \ {v q.1 q.2.2})).card = 8 := by
        rw [card_insert_of_notMem hu', card_sdiff_of_subset (singleton_subset_iff.2 hvm),
          card_singleton]
        change pc G q.1 q.2.2 - 1 + 1 = 8
        omega
      have hin : insert q.2.2 (priv G q.1 q.2.2 \ {v q.1 q.2.2}) ⊆ nbo G (v q.1 q.2.2) :=
        insert_subset (mem_nbo.2 m7.symm) hp
      have hcv := cd_eq (G := G) (v q.1 q.2.2)
      have hle := card_le_card hin
      refine ⟨t2, by rw [m5, c2], q.2.2, v q.1 q.2.2, m6, m4, ?_, by omega, ?_⟩
      · rw [m5]
        intro h
        exact m1 _ (mem_singleton_self _) (mem_sel.1 (mem_sdiff.1 h).1).1
      · have hsub : multi G (repl q.1 {q.2.2} {v q.1 q.2.2}) (v q.1 q.2.2) ⊆
            nbo G (v q.1 q.2.2) \ insert q.2.2 (priv G q.1 q.2.2 \ {v q.1 q.2.2}) := by
          intro a ha
          obtain ⟨ha1, ha2⟩ := mem_multi.1 ha
          refine mem_sdiff.2 ⟨mem_nbo.2 ha1, fun h => ?_⟩
          rcases mem_insert.1 h with rfl | h
          · rw [m4, card_singleton] at ha2; omega
          · have hs := mem_priv.1 (mem_sdiff.1 h).1
            have : sel G (repl q.1 {q.2.2} {v q.1 q.2.2}) a ⊆ {v q.1 q.2.2} := by
              intro b hb
              obtain ⟨hb, hab⟩ := mem_sel.1 hb
              rcases mem_union.1 hb with hb | hb
              · obtain ⟨hb, hb'⟩ := mem_sdiff.1 hb
                have : b ∈ sel G q.1 a := mem_sel.2 ⟨hb, hab⟩
                rw [hs] at this
                exact absurd this hb'
              · exact hb
            have := card_le_card this
            rw [card_singleton] at this; omega
        have := card_le_card hsub
        rw [card_sdiff_of_subset hin, c8] at this
        have := hD (v q.1 q.2.2)
        omega
  · intro r _
    have := bb_pos (G := G) k r.1
    positivity
  · intro q hq
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := fact q hq
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := more q hq
    refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
    have hav : FreeVolume.avail G (repl q.1 {q.2.2} {v q.1 q.2.2}) ⊆ FreeVolume.avail G q.1 := by
      intro a ha
      simp only [FreeVolume.avail, mem_filter, mem_univ, true_and] at ha ⊢
      rw [disjoint_left] at ha ⊢
      intro b hb hba
      by_cases hbu : b = q.2.2
      · subst hbu
        have hvJ : v q.1 q.2.2 ∈ repl q.1 {q.2.2} {v q.1 q.2.2} :=
          mem_union_right _ (mem_singleton_self _)
        have hv' := ha hvJ
        rw [mem_nb] at hba hv'
        push Not at hv'
        rcases hba with e | hba
        · exact hv'.2 (e ▸ m7)
        · rcases nbrs q hq a hba.symm with rfl | h
          · have : (sel G (repl q.1 {q.2.2} {v q.1 q.2.2}) q.2.1).Nonempty := by
              rw [m5, ← card_pos, card_sdiff_of_subset (singleton_subset_iff.2 h3),
                (mem_tripL.1 h2).1, card_singleton]; omega
            obtain ⟨c, hc⟩ := this
            exact ha (mem_sel.1 hc).1 (mem_nb.2 (Or.inr (mem_sel.1 hc).2))
          · exact hv'.2 (h6 a h _ (mem_priv.2 h7) fun e => hv'.1 e.symm)
      · exact ha (mem_union_left _ (mem_sdiff.2 ⟨hb, by simpa using hbu⟩)) hba
    have hr : ratio G k (repl q.1 {q.2.2} {v q.1 q.2.2}) ≤ ratio G k q.1 + 0 := by
      rw [add_zero]
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hav) (Nat.cast_nonneg _)
    have := bb_le (A := 1) hr le_rfl (by norm_num [Lz])
    rwa [one_mul] at this
  · intro r hr Q hQ hQr
    refine card_le_one.2 fun q hq q' hq' => ?_
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := more q (hQ hq)
    obtain ⟨m1', m2', m3', m4', m5', m6', m7'⟩ := more q' (hQ hq')
    have kk : key q = key q' := (hQr q hq).trans (hQr q' hq').symm
    simp only [key, Sigma.mk.injEq, heq_eq_eq] at kk
    obtain ⟨k1, k2⟩ := kk
    have hu : q.2.2 = q'.2.2 := singleton_injective (by rw [← m6, ← m6', k1, k2])
    have hv' : v q.1 q.2.2 = v q'.1 q'.2.2 := singleton_injective (by rw [← m4, ← m4', k1, hu])
    have u := repl_undo m2 m1
    rw [k1, hv', hu, repl_undo m2' m1'] at u
    obtain ⟨I, z, x⟩ := q
    obtain ⟨I', z', x'⟩ := q'
    simp only at u k2 hu
    subst u; subst hu; subst k2; rfl

end

end FixedSize.Nine
