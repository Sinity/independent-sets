import FixedNine.Swaps
import FixedSize.Peel

/-!
# Exchanges with available vertices

They are grouped by independent sets with one more vertex. If all complete components have the same
order `a`, then the loss at such a set `K` is at most `(k + 1) / k ^ 2 * Gam b a u` for each selected
vertex on an induced path. Here `u` is the number of vertices available for `K` divided by `k`, and the
vertex has fewer than `b` private neighbours. The value `a = 0` stands for no complete component.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Nine

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem avail_erase {m : ℕ} {K : Finset V} (hK : K ∈ ind G m) {y : V} (hy : y ∈ K) :
    (FreeVolume.avail G (K.erase y)).card = (FreeVolume.avail G K).card + 1 + pc G K y := by
  have yav : y ∉ FreeVolume.avail G K := fun h => by
    rw [mem_avail, disjoint_left] at h; exact h hy (self_mem_nb G y)
  have yp : y ∉ priv G K y := fun h => G.irrefl (priv_adj h).2
  have d : Disjoint (insert y (FreeVolume.avail G K)) (priv G K y) := by
    rw [disjoint_left]
    intro a ha hp
    rcases mem_insert.1 ha with rfl | ha
    · exact yp hp
    · rw [mem_avail, disjoint_left] at ha
      exact ha hy (mem_nb.2 (Or.inr (priv_adj hp).2))
  have e : FreeVolume.avail G (K.erase y) = insert y (FreeVolume.avail G K) ∪ priv G K y := by
    ext a
    rw [mem_union, mem_insert, mem_avail, mem_avail, mem_priv]
    constructor
    · intro h
      rw [disjoint_left] at h
      by_cases ha : Disjoint K (nb G a)
      · exact Or.inl (Or.inr ha)
      · obtain ⟨b, hb, hba⟩ := not_disjoint_iff.1 ha
        have only : ∀ b ∈ K, b ∈ nb G a → b = y := fun b hb hba => by
          by_contra hn; exact h (mem_erase.2 ⟨hn, hb⟩) hba
        obtain rfl := only b hb hba
        rcases mem_nb.1 hba with e | hadj
        · exact Or.inl (Or.inl e.symm)
        · right
          ext c
          rw [mem_sel, mem_singleton]
          exact ⟨fun h => only c h.1 (mem_nb.2 (Or.inr h.2)), fun e => e ▸ ⟨hb, hadj⟩⟩
    · rintro ((rfl | h) | h)
      · rw [disjoint_left]
        intro b hb hba
        obtain ⟨hne, hb⟩ := mem_erase.1 hb
        exact (mem_nb.1 hba).elim (fun e => hne e) fun e => (mem_ind.1 hK).1 _ hy b hb e
      · exact disjoint_of_subset_left (erase_subset _ _) h
      · rw [disjoint_left]
        intro b hb hba
        obtain ⟨hne, hb⟩ := mem_erase.1 hb
        rcases mem_nb.1 hba with rfl | e
        · rw [sel_empty_of_mem hK hb] at h
          exact (singleton_nonempty y).ne_empty h.symm
        · have : b ∈ sel G K a := mem_sel.2 ⟨hb, e⟩
          rw [h] at this; exact hne (mem_singleton.1 this)
  rw [e, card_union_of_disjoint d, card_insert_of_notMem yav]; rfl

theorem ratio_erase {k m : ℕ} {K : Finset V} (hK : K ∈ ind G m) {y : V} (hy : y ∈ K) :
    ratio G k (K.erase y) = ratio G k K + (1 + (pc G K y : ℝ)) / k := by
  unfold ratio
  rw [avail_erase hK hy, ← add_div]
  push_cast; ring

/-- A sum of absolute differences of numbers between `0` and `9`. -/
theorem spread (K : Finset V) (p : V → ℝ) (h0 : ∀ x ∈ K, 0 ≤ p x) (h9 : ∀ x ∈ K, p x ≤ 9) :
    ∑ x ∈ K, ∑ y ∈ K, |p x - p y| ≤ 9 / 2 * (K.card : ℝ) ^ 2 := by
  have h : ∀ x ∈ K, ∀ y ∈ K, |p x - p y| ≤ p x + p y - 2 / 9 * (p x * p y) := by
    intro x hx y hy
    have a := h0 x hx; have b := h0 y hy; have c := h9 x hx; have d := h9 y hy
    rw [abs_le]
    constructor <;> nlinarith
  refine (sum_le_sum fun x hx => sum_le_sum fun y hy => h x hx y hy).trans ?_
  have e : ∑ x ∈ K, ∑ y ∈ K, (p x + p y - 2 / 9 * (p x * p y)) =
      2 * (K.card * ∑ x ∈ K, p x) - 2 / 9 * ((∑ x ∈ K, p x) * ∑ x ∈ K, p x) := by
    rw [sum_mul_sum]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    ring
  rw [e]
  nlinarith [sq_nonneg (9 * (K.card : ℝ) - 2 * ∑ x ∈ K, p x)]

/-- The cost of one selected vertex. -/
def Gam (b a : ℕ) (x : ℝ) : ℝ := if a = 0 then 9 / 4 * gg x else
  max (9 / 4 * gg x) (max (((b - a : ℕ) : ℝ) * gd a 10 x) (((a - 1 : ℕ) : ℝ) * gd 2 (max 2 a) x))

theorem Gam_anti {b a : ℕ} (ha : a ≤ 10) {x y : ℝ} (hx : -1 < x) (h : x ≤ y) :
    Gam b a y ≤ Gam b a x := by
  have g := gg_anti (by linarith) h
  unfold Gam
  split_ifs with h0
  · linarith
  · have a1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.pos_of_ne_zero h0
    refine max_le_max (by linarith) (max_le_max ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (gd_anti ha (by linarith) h) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (gd_anti (le_max_left _ _) (by push_cast; linarith) h)
        (Nat.cast_nonneg _)

theorem gg_le_Gam (b a : ℕ) (x : ℝ) : 9 / 4 * gg x ≤ Gam b a x := by
  unfold Gam; split_ifs; exacts [le_rfl, le_max_left _ _]

theorem Gam_nonneg {b a : ℕ} {x : ℝ} (hx : -1 < x) : 0 ≤ Gam b a x :=
  le_trans (by have := gg_nonneg (x := x) (by linarith); linarith) (gg_le_Gam b a x)

theorem Gam_mono {b b' : ℕ} (h : b ≤ b') {a : ℕ} (ha : a ≤ 10) {x : ℝ} (hx : -1 < x) :
    Gam b a x ≤ Gam b' a x := by
  unfold Gam
  split_ifs with h0
  · exact le_rfl
  · have a1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.pos_of_ne_zero h0
    refine max_le_max le_rfl (max_le_max ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : b - a ≤ b' - a))
      (gd_nonneg ha (by linarith))

variable (G) in
/-- All complete components have order `a`. -/
def Pad (a : ℕ) : Prop := ∀ v, ¬ OnPath G v → cd G v = a

theorem Pad.pc_eq {a : ℕ} (hp : Pad G a) {k : ℕ} {K : Finset V} (hK : K ∈ ind G k) {y : V} (hy : y ∈ K)
    (hn : ¬ OnPath G y) : pc G K y + 1 = a := by
  have e : nbo G y ⊆ priv G K y := by
    intro v hv
    have hv' := mem_nbo.1 hv
    rw [mem_priv]
    ext b
    rw [mem_sel, mem_singleton]
    constructor
    · rintro ⟨hb, hvb⟩
      have : b ∈ nb G y := nb_adj hn (mem_nb.2 (Or.inr hv')) hvb
      exact (mem_nb.1 this).resolve_right fun h => (mem_ind.1 hK).1 _ hy b hb h
    · rintro rfl; exact ⟨hy, hv'.symm⟩
  have h1 := card_le_card e
  have h2 := pc_lt (G := G) K y
  have h3 := hp y hn
  rw [cd_eq] at h2 h3
  have h4 : pc G K y = (priv G K y).card := rfl
  omega

theorem _root_.FixedSize.OnPath.two_le {v : V} (h : OnPath G v) : 2 ≤ cd G v := by
  obtain ⟨x, u, y, _, h2, h3, _, h5⟩ := h
  rcases h5 with rfl | rfl | rfl
  exacts [two_le_cd h2.symm, two_le_cd h2, two_le_cd h3.symm]

/-- The bound for the number of private neighbours. -/
def lv (G : SimpleGraph V) (K : Finset V) (x : V) : ℕ := if pc G K x = 9 then 10 else 9

/-- A pair with one vertex in a complete component. -/
theorem cross {a b k : ℕ} (ha : 0 < a) (ha' : a ≤ 10) (hk : 0 < k) {u s p : ℝ} (hu : 0 ≤ u)
    (hs : 2 ≤ s) (hs' : s ≤ 10) (hp : 0 ≤ p) (hb : p + 1 ≤ b) :
    -(Gam b a u / k) ≤ (1 / (u + a / k + s) - 1 / (u + a / k + a)) +
      (1 / (u + (1 + p) / k + a) - 1 / (u + (1 + p) / k + s)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have a10 : (a : ℝ) ≤ 10 := by exact_mod_cast ha'
  have c0 : u ≤ u + a / k := by have : 0 ≤ (a : ℝ) / k := by positivity
                                linarith
  have c1 : u ≤ u + (1 + p) / k := by have : 0 ≤ (1 + p) / k := by positivity
                                      linarith
  have G0 : 0 ≤ Gam b a u / k := div_nonneg (Gam_nonneg (by linarith)) hk0.le
  have h0 : a ≠ 0 := ha.ne'
  have M1 : ((b - a : ℕ) : ℝ) * gd a 10 u ≤ Gam b a u := by
    unfold Gam; rw [ite_eq_right h0]; exact (le_max_left _ _).trans (le_max_right _ _)
  have M2 : ((a - 1 : ℕ) : ℝ) * gd 2 (max 2 a) u ≤ Gam b a u := by
    unfold Gam; rw [ite_eq_right h0]; exact (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total (a : ℝ) s with h | h
  · rcases le_total (a : ℝ) (1 + p) with h' | h'
    · have cc : u + a / k ≤ u + (1 + p) / k := by
        have := div_le_div_of_nonneg_right h' hk0.le; linarith
      have r := (gd_change (i := a) (j := 10) ha (hu.trans c0) cc le_rfl h
        (by exact_mod_cast hs')).2
      have g1 := gd_anti ha' (by linarith) c0
      have g0 : 0 ≤ gd a 10 u := gd_nonneg ha' (by linarith)
      have hab : a ≤ b := by exact_mod_cast (h'.trans (by linarith : 1 + p ≤ b))
      have e : (u + (1 + p) / k - (u + a / k)) = (1 + p - a) / k := by ring
      rw [e] at r
      have q1 : (1 + p - a) / k * gd a 10 (u + a / k) ≤ (1 + p - a) / k * gd a 10 u :=
        mul_le_mul_of_nonneg_left g1 (div_nonneg (by linarith) hk0.le)
      have q2 : (1 + p - a) * gd a 10 u ≤ Gam b a u := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ g0) M1
        rw [Nat.cast_sub hab]; linarith
      have q3 := div_le_div_of_nonneg_right q2 hk0.le
      have q4 : (1 + p - a) / k * gd a 10 u = (1 + p - a) * gd a 10 u / k := by ring
      linarith
    · have cc : u + (1 + p) / k ≤ u + a / k := by
        have := div_le_div_of_nonneg_right h' hk0.le; linarith
      have r := (gd_change (i := a) (j := 10) ha (hu.trans c1) cc le_rfl h
        (by exact_mod_cast hs')).1
      linarith
  · have m : max 2 a = a := max_eq_right (by exact_mod_cast hs.trans h)
    rw [m] at M2
    have a2 : 2 ≤ a := by exact_mod_cast hs.trans h
    rcases le_total (a : ℝ) (1 + p) with h' | h'
    · have cc : u + a / k ≤ u + (1 + p) / k := by
        have := div_le_div_of_nonneg_right h' hk0.le; linarith
      have r := (gd_change (i := 2) (j := a) (by norm_num) (hu.trans c0) cc
        (by exact_mod_cast hs) h le_rfl).1
      linarith
    · have cc : u + (1 + p) / k ≤ u + a / k := by
        have := div_le_div_of_nonneg_right h' hk0.le; linarith
      have r := (gd_change (i := 2) (j := a) (by norm_num) (hu.trans c1) cc
        (by exact_mod_cast hs) h le_rfl).2
      have g1 := gd_anti a2 (by push_cast; linarith) c1
      have g0 : 0 ≤ gd 2 a u := gd_nonneg a2 (by push_cast; linarith)
      have e : (u + a / k - (u + (1 + p) / k)) = (a - (1 + p)) / k := by ring
      rw [e] at r
      have q1 : (a - (1 + p)) / k * gd 2 a (u + (1 + p) / k) ≤ (a - (1 + p)) / k * gd 2 a u :=
        mul_le_mul_of_nonneg_left g1 (div_nonneg (by linarith) hk0.le)
      have q2 : (a - (1 + p)) * gd 2 a u ≤ Gam b a u := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ g0) M2
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      have q3 := div_le_div_of_nonneg_right q2 hk0.le
      have q4 : (a - (1 + p)) / k * gd 2 a u = (a - (1 + p)) * gd 2 a u / k := by ring
      linarith

/-- **Losses of exchanges with available vertices.** -/
theorem free_loss (hD : ∀ v, cd G v ≤ 10) {a : ℕ} (hp : Pad G a) {k : ℕ} (hk : 0 < k) :
    -((k + 1) / k ^ 2 * ∑ K ∈ ind G (k + 1), ∑ x ∈ K.filter (OnPath G),
      Gam (lv G K x) a (ratio G k K)) ≤
      1 / k * ∑ I ∈ ind G k, ∑ q ∈ univ.filter (fun q : V × V => Avl G I q.1 q.2),
        (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have re : ∑ I ∈ ind G k, ∑ q ∈ univ.filter (fun q : V × V => Avl G I q.1 q.2),
        (fr G (ratio G k I) q.1 - fr G (ratio G k I) q.2) =
      ∑ K ∈ ind G (k + 1), ∑ q ∈ K.offDiag,
        (fr G (ratio G k (K.erase q.2)) q.1 - fr G (ratio G k (K.erase q.2)) q.2) := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun t _ => ⟨insert t.2.2 t.1, t.2⟩) (fun t _ => ⟨t.1.erase t.2.2, t.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨a, b⟩ := mem_sigma.1 ht
      obtain ⟨h1, h3⟩ := (mem_filter.1 b).2
      rw [mem_avail, disjoint_left] at h3
      obtain ⟨hi, hc⟩ := mem_ind.1 a
      have hy : t.2.2 ∉ t.1 := fun h => h3 h (self_mem_nb G _)
      have hn : ∀ b ∈ t.1, ¬ G.Adj t.2.2 b := fun b hb h => h3 hb (mem_nb.2 (Or.inr h))
      refine mem_sigma.2 ⟨mem_ind.2 ⟨?_, by rw [card_insert_of_notMem hy, hc]⟩, ?_⟩
      · intro c hc d hd
        rcases mem_insert.1 hc with rfl | hc <;> rcases mem_insert.1 hd with rfl | hd
        · exact G.irrefl
        · exact hn d hd
        · exact fun h => hn c hc h.symm
        · exact hi c hc d hd
      · exact mem_offDiag.2 ⟨mem_insert_of_mem h1, mem_insert_self _ _, fun e => hy (e ▸ h1)⟩
    · intro t ht
      obtain ⟨a, b⟩ := mem_sigma.1 ht
      obtain ⟨h1, h3, h4⟩ := mem_offDiag.1 b
      obtain ⟨hi, hc⟩ := mem_ind.1 a
      refine mem_sigma.2 ⟨mem_ind.2 ⟨fun c hc d hd => hi c (mem_of_mem_erase hc) d
        (mem_of_mem_erase hd), by rw [card_erase_of_mem h3, hc]; rfl⟩,
        mem_filter.2 ⟨mem_univ _, mem_erase.2 ⟨h4, h1⟩, ?_⟩⟩
      rw [mem_avail, disjoint_left]
      intro c hc' hcy
      obtain ⟨hne, hc'⟩ := mem_erase.1 hc'
      exact (mem_nb.1 hcy).elim hne (hi _ h3 c hc')
    · intro t ht
      obtain ⟨a, b⟩ := mem_sigma.1 ht
      obtain ⟨h1, h3⟩ := (mem_filter.1 b).2
      rw [mem_avail, disjoint_left] at h3
      have hy : t.2.2 ∉ t.1 := fun h => h3 h (self_mem_nb G _)
      exact Sigma.ext (erase_insert hy) HEq.rfl
    · intro t ht
      obtain ⟨a, b⟩ := mem_sigma.1 ht
      exact Sigma.ext (insert_erase (mem_offDiag.1 b).2.1) HEq.rfl
    · intro t ht
      obtain ⟨a, b⟩ := mem_sigma.1 ht
      obtain ⟨h1, h3⟩ := (mem_filter.1 b).2
      rw [mem_avail, disjoint_left] at h3
      have hy : t.2.2 ∉ t.1 := fun h => h3 h (self_mem_nb G _)
      simp only [erase_insert hy]
  have each : ∀ K ∈ ind G (k + 1), -((k + 1) / k * ∑ x ∈ K.filter (OnPath G),
      Gam (lv G K x) a (ratio G k K)) ≤ ∑ q ∈ K.offDiag,
        (fr G (ratio G k (K.erase q.2)) q.1 - fr G (ratio G k (K.erase q.2)) q.2) := by
    intro K hK
    have hc := (mem_ind.1 hK).2
    set u := ratio G k K with hu
    have hu0 : 0 ≤ u := ratio_nonneg k K
    have g0 : 0 ≤ gg u := gg_nonneg (by linarith)
    set w : V → ℝ := fun x => Gam (lv G K x) a u with hw
    have w0 : ∀ x, 9 / 4 * gg u ≤ w x := fun x => gg_le_Gam _ _ _
    have w1 : ∀ x, 0 ≤ w x := fun x => le_trans (by linarith) (w0 x)
    set F : V × V → ℝ := fun q =>
      fr G (ratio G k (K.erase q.2)) q.1 - fr G (ratio G k (K.erase q.2)) q.2 with hF
    have sym : ∑ q ∈ K.offDiag, F q = ∑ q ∈ K.offDiag, F q.swap := by
      refine sum_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_ ?_ ?_ ?_ <;>
        intro q hq <;> simp only [mem_offDiag, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
          at hq ⊢ <;> exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩
    have p9 : ∀ x, (pc G K x : ℝ) + 1 ≤ lv G K x := by
      intro x
      have h := pc_lt (G := G) K x
      have h' := hD x
      have : pc G K x + 1 ≤ lv G K x := by unfold lv; split_ifs <;> omega
      exact_mod_cast this
    have er : ∀ x ∈ K, ratio G k (K.erase x) = u + (1 + (pc G K x : ℝ)) / k := fun x hx =>
      ratio_erase hK hx
    have er' : ∀ y ∈ K, ¬ OnPath G y → ratio G k (K.erase y) = u + a / k := fun y hy hn => by
      rw [er y hy, ← hp.pc_eq hK hy hn]; push_cast; ring
    have cr : ∀ x ∈ K, OnPath G x → ∀ y ∈ K, ¬ OnPath G y → -(w x / k) ≤ F (x, y) + F (y, x) := by
      intro x hx hxP y hy hyP
      have h1 := hp y hyP
      have h2 := cd_pos (G := G) y
      have h3 := hD y
      have := cross (a := a) (b := lv G K x) (k := k) (s := cd G x) (by omega) (by omega) hk hu0
        (by exact_mod_cast hxP.two_le) (by exact_mod_cast hD x) (Nat.cast_nonneg (pc G K x)) (p9 x)
      simp only [hF, fr]
      rw [er x hx, er' y hy hyP, h1]
      exact this
    set T : V × V → ℝ := fun q => if OnPath G q.1 then (if OnPath G q.2 then
      gg u / k * |(pc G K q.1 : ℝ) - pc G K q.2| else w q.1 / k) else
      (if OnPath G q.2 then w q.2 / k else 0) with hT
    have pair : ∀ q ∈ K.offDiag, -T q ≤ F q + F q.swap := by
      intro q hq
      obtain ⟨h1, h3, h4⟩ := mem_offDiag.1 hq
      simp only [hT]
      split_ifs with hP1 hP2 hP2
      · have e1 := er _ h1
        have e2 := er _ h3
        have r1 : u ≤ ratio G k (K.erase q.1) := by
          rw [e1]; have : (0 : ℝ) ≤ (1 + pc G K q.1) / k := by positivity
          linarith
        have r2 : u ≤ ratio G k (K.erase q.2) := by
          rw [e2]; have : (0 : ℝ) ≤ (1 + pc G K q.2) / k := by positivity
          linarith
        have dd : ratio G k (K.erase q.2) - ratio G k (K.erase q.1) =
            ((pc G K q.2 : ℝ) - pc G K q.1) / k := by rw [e1, e2]; ring
        have a1 : (2 : ℝ) ≤ cd G q.1 := by exact_mod_cast hP1.two_le
        have a2 : (2 : ℝ) ≤ cd G q.2 := by exact_mod_cast hP2.two_le
        have b1 : (cd G q.1 : ℝ) ≤ 10 := by exact_mod_cast hD _
        have b2 : (cd G q.2 : ℝ) ≤ 10 := by exact_mod_cast hD _
        have gen (c c' s t : ℝ) (h : u ≤ c) (h' : c ≤ c') (hs : 2 ≤ s) (ht : 2 ≤ t) (hs' : s ≤ 10)
            (ht' : t ≤ 10) : |(1 / (c + s) - 1 / (c + t)) - (1 / (c' + s) - 1 / (c' + t))| ≤
              (c' - c) * gg u := by
          have m : (c' - c) * gg c ≤ (c' - c) * gg u :=
            mul_le_mul_of_nonneg_left (gg_anti (by linarith) h) (by linarith)
          have p : 0 ≤ (c' - c) * gg u := mul_nonneg (by linarith) g0
          rcases le_total s t with hst | hst
          · have := recip_change (by linarith) h' hs hst ht'
            rw [abs_le]; constructor <;> linarith [this.1, this.2]
          · have := recip_change (by linarith) h' ht hst hs'
            rw [abs_le]; constructor <;> linarith [this.1, this.2]
        simp only [hF, Prod.fst_swap, Prod.snd_swap, fr]
        rcases le_total (ratio G k (K.erase q.1)) (ratio G k (K.erase q.2)) with h | h
        · have g := (abs_le.1 (gen _ _ _ _ r1 h a1 a2 b1 b2)).2
          rw [dd] at g
          have : ((pc G K q.2 : ℝ) - pc G K q.1) / k * gg u ≤
              gg u / k * |(pc G K q.1 : ℝ) - pc G K q.2| := by
            rw [show ((pc G K q.2 : ℝ) - pc G K q.1) / k * gg u =
              gg u / k * ((pc G K q.2 : ℝ) - pc G K q.1) by ring]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        · have g := (abs_le.1 (gen _ _ _ _ r2 h a1 a2 b1 b2)).1
          have dd' : ratio G k (K.erase q.1) - ratio G k (K.erase q.2) =
            ((pc G K q.1 : ℝ) - pc G K q.2) / k := by rw [e1, e2]; ring
          rw [dd'] at g
          have : ((pc G K q.1 : ℝ) - pc G K q.2) / k * gg u ≤
              gg u / k * |(pc G K q.1 : ℝ) - pc G K q.2| := by
            rw [show ((pc G K q.1 : ℝ) - pc G K q.2) / k * gg u =
              gg u / k * ((pc G K q.1 : ℝ) - pc G K q.2) by ring]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
          linarith
      · exact cr _ h1 hP1 _ h3 hP2
      · have := cr _ h3 hP2 _ h1 hP1
        change _ ≤ F q + F (q.2, q.1)
        linarith
      · have e : (cd G q.1 : ℝ) = cd G q.2 := by rw [hp _ hP1, hp _ hP2]
        simp only [hF, Prod.fst_swap, Prod.snd_swap, fr, e]
        simp
    have T0 : ∀ q, 0 ≤ T q := by
      intro q
      simp only [hT]
      have := w1 q.1
      have := w1 q.2
      split_ifs <;> positivity
    have s1 := sum_le_sum pair
    rw [sum_add_distrib, ← sym, sum_neg_distrib] at s1
    set P := K.filter (OnPath G) with hP
    set M := K.filter (fun x => ¬ OnPath G x) with hM
    have hPM : (P.card : ℝ) + M.card = k + 1 := by
      have := card_filter_add_card_filter_not (s := K) (OnPath G)
      rw [hc] at this
      exact_mod_cast this
    have s2 : ∑ q ∈ K.offDiag, T q ≤ 2 * ((k + 1) / k * ∑ x ∈ P, w x) := by
      have sub : K.offDiag ⊆ K ×ˢ K := fun q hq => by
        obtain ⟨h1, h3, _⟩ := mem_offDiag.1 hq
        exact mem_product.2 ⟨h1, h3⟩
      refine (sum_le_sum_of_subset_of_nonneg sub fun q _ _ => T0 q).trans ?_
      rw [sum_product]
      have in1 : ∑ x ∈ P, ∑ y ∈ P, gg u / k * |(pc G K x : ℝ) - pc G K y| ≤
          2 * (P.card / k * ∑ x ∈ P, w x) := by
        have := spread P (fun x => (pc G K x : ℝ)) (fun _ _ => Nat.cast_nonneg _) (fun x _ => by
          have h := pc_lt (G := G) K x
          have h' := hD x
          exact_mod_cast (by omega : pc G K x ≤ 9))
        have t1 := mul_le_mul_of_nonneg_left this (div_nonneg g0 hk0.le)
        have t2 : (P.card : ℝ) * (9 / 4 * gg u) ≤ ∑ x ∈ P, w x := by
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x _ => w0 x
        have t3 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ (P.card : ℝ) / k)
        simp only [← mul_sum]
        refine t1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left t3 (by norm_num :
          (0 : ℝ) ≤ 2)))
        field_simp; ring
      have e : ∑ x ∈ K, ∑ y ∈ K, T (x, y) =
          (∑ x ∈ P, ∑ y ∈ P, gg u / k * |(pc G K x : ℝ) - pc G K y|) +
            2 * (M.card / k * ∑ x ∈ P, w x) := by
        have half : ∀ f : V → ℝ, ∑ x ∈ K, f x = ∑ x ∈ P, f x + ∑ x ∈ M, f x := fun f =>
          (sum_filter_add_sum_filter_not K (OnPath G) f).symm
        have hPm : ∀ x ∈ P, OnPath G x := fun x hx => (mem_filter.1 hx).2
        have hMm : ∀ x ∈ M, ¬ OnPath G x := fun x hx => (mem_filter.1 hx).2
        have b1 : ∑ x ∈ P, ∑ y ∈ K, T (x, y) = ∑ x ∈ P, ((∑ y ∈ P, gg u / k *
            |(pc G K x : ℝ) - pc G K y|) + M.card * (w x / k)) := by
          refine sum_congr rfl fun x hx => ?_
          rw [half, ← nsmul_eq_mul, ← sum_const]
          congr 1
          · exact sum_congr rfl fun y hy => by simp only [hT, hPm x hx, hPm y hy, ite_true]
          · exact sum_congr rfl fun y hy => by simp only [hT, hPm x hx, hMm y hy, ite_true, ite_false]
        have b2 : ∑ x ∈ M, ∑ y ∈ K, T (x, y) = ∑ _x ∈ M, ∑ y ∈ P, w y / k := by
          refine sum_congr rfl fun x hx => ?_
          rw [half, sum_eq_zero (s := M), add_zero]
          · exact sum_congr rfl fun y hy => by simp only [hT, hMm x hx, hPm y hy, ite_true, ite_false]
          · exact fun y hy => by simp only [hT, hMm x hx, hMm y hy, ite_false]
        rw [half, b1, b2, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]
        ring
      rw [e, ← hPM]
      have : ((P.card : ℝ) + M.card) / k * ∑ x ∈ P, w x =
          P.card / k * ∑ x ∈ P, w x + M.card / k * ∑ x ∈ P, w x := by ring
      rw [this]
      linarith
    linarith
  rw [re]
  have := mul_le_mul_of_nonneg_left (sum_le_sum each) (one_div_pos.2 hk0).le
  rw [sum_neg_distrib, ← mul_sum] at this
  refine le_trans (le_of_eq ?_) this
  field_simp

end FixedSize.Nine
