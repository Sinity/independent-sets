import FixedNine.Moves

/-!
# The balance at one vertex

`income` and `cost` collect all payments at a vertex with several selected neighbours. The table
inequalities of `Data` leave the reserve `rho`.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Nine

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Contribution of one selected neighbour after its payments, in units of `1 / 100000`. -/
def hitR (I : Finset V) (x : V) : ℝ :=
  100000 * betaR (cd G x) - ((qv G I x + tv G I x : ℕ) : ℝ) / ((cd G x : ℝ) - 1 - pc G I x)

def income (I : Finset V) (z : V) : ℝ :=
  (if z ∈ pairL G I then (pw G I z : ℝ) / 1000 * low G 21429 (qv G I) I z else 0) +
  (if z ∈ tripL G I then (low G 3750 (tv G I) I z : ℝ) else 0) +
  (if (sel G I z).card = 2 then
    ∑ x ∈ sel G I z, ((priv G I x \ nbo G z).card : ℝ) * tr (cd G x) (cd G z) else 0) +
  (if z ∈ tripL G I then ((leaf (G := G) I z).card : ℝ) * 1200 else 0)

def cost (I : Finset V) (z : V) : ℝ :=
  recP G I z * (551 / 1000) + recT G I z * (551 / 1000) +
  (if (sel G I z).card = 2 then
    ∑ h ∈ sel G I z, ((cd G h - 2 : ℕ) : ℝ) * (1102 / 1000 * tr (cd G z) (cd G h)) else 0) +
  (if recL (G := G) I z then 4176 else 0) +
  (if z ∈ pairL G I ∧ Special G I z then 1200 else 0)

def Flag (I : Finset V) (z : V) : Prop := (sel G I z).card = 2 ∧ ∃ x ∈ sel G I z, cd G x < cd G z

/-- Reserve, in units of `1 / 100000`. -/
def rho (I : Finset V) (z : V) : ℝ := if Flag G I z then (flg (cd G z) : ℝ) else
  (((sel G I z).card - 1 : ℕ) : ℝ) * ord (cd G z)

variable {G}

theorem hitR_eq (hD : ∀ v, cd G v ≤ 10) {I : Finset V} {x z : V} (hx : x ∈ sel G I z)
    (h2 : 2 ≤ (sel G I z).card) :
    ((hit (cd G x) (pc G I x) : ℤ) : ℝ) = 2520000 * hitR G I x := by
  have h := pc_lt' hx h2
  rw [hit_cast (by omega) (hD x) h]
  unfold hitR qv tv
  ring

theorem low_pair {N : ℕ} {q : V → ℕ} {I : Finset V} {z x y : V} (he : sel G I z = {x, y})
    (hx : q x ≤ N) : low G N q I z = min (q x) (q y) := by
  unfold low
  have : (range N).filter (fun a => ∀ w ∈ sel G I z, a < q w) =
      (range N).filter (fun a => a < min (q x) (q y)) := by
    refine filter_congr fun a _ => ?_
    rw [he]; simp
  rw [this, card_lt_range ((min_le_left _ _).trans hx)]

theorem low_trip {N : ℕ} {q : V → ℕ} {I : Finset V} {z x y w : V} (he : sel G I z = {x, y, w})
    (hx : q x ≤ N) : low G N q I z = min (q x) (min (q y) (q w)) := by
  unfold low
  have : (range N).filter (fun a => ∀ w ∈ sel G I z, a < q w) =
      (range N).filter (fun a => a < min (q x) (min (q y) (q w))) := by
    refine filter_congr fun a _ => ?_
    rw [he]; simp
  rw [this, card_lt_range ((min_le_left _ _).trans hx)]

theorem card_priv_sdiff (I : Finset V) (x z : V) :
    (priv G I x \ nbo G z).card = pc G I x - ov G I z x := by
  rw [card_sdiff, inter_comm]; rfl

theorem income_nonneg (I : Finset V) (z : V) : 0 ≤ income G I z := by
  unfold income
  have : 0 ≤ ∑ x ∈ sel G I z, ((priv G I x \ nbo G z).card : ℝ) * tr (cd G x) (cd G z) :=
    sum_nonneg fun _ _ => by positivity
  split_ifs <;> positivity

theorem betaR_scaled {s : ℕ} (h : 2 ≤ s) (h' : s ≤ 10) :
    ((beta s : ℤ) : ℝ) = 2520000 * (100000 * betaR s) := by
  rw [beta_cast h h']; ring

/-- Two selected neighbours. -/
theorem local_two (hD : ∀ v, cd G v ≤ 10) {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {z : V}
    (h2 : (sel G I z).card = 2) : rho G I z + 100000 * betaR (cd G z) + cost G I z ≤
      ∑ x ∈ sel G I z, hitR G I x + income G I z := by
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 h2
  have hx : x ∈ sel G I z := by rw [he]; simp
  have hy : y ∈ sel G I z := by rw [he]; simp
  have ex := hitR_eq hD hx h2.ge
  have ey := hitR_eq hD hy h2.ge
  have px := pc_lt' hx h2.ge
  have py := pc_lt' hy h2.ge
  have hs : 3 ≤ cd G z := by
    have := card_le_card (sel_sub (G := G) I z)
    rw [cd_eq]; omega
  have ez := betaR_scaled (by omega : 2 ≤ cd G z) (hD z)
  have ok := okPair_true hs (hD z) (by omega) (hD x) px (by omega) (hD y) py
  have h2' : 2 ≤ (sel G I z).card := h2.ge
  -- the costs
  have cP : (recP G I z : ℝ) * (551 / 1000) * 2520000 = (circB (cd G z) (cd G x) (cd G y) : ℤ) := by
    unfold recP circB
    by_cases hc : (3 ≤ cd G x ∧ cd G x ≤ 6 ∧ mm (cd G x) ≤ cd G z) ∧
        (3 ≤ cd G y ∧ cd G y ≤ 6 ∧ mm (cd G y) ≤ cd G z)
    · rw [ite_eq_left hc, ite_eq_left ⟨h2, by rw [he]; simpa using hc⟩]
      push_cast; ring
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ?_]
      · simp
      · have := h.2; rw [he] at this; simpa using this
  have cT : (recT G I z : ℝ) * (551 / 1000) * 2520000 = (circD (cd G z) (cd G x) (cd G y) : ℤ) := by
    unfold recT circD
    by_cases hc : cd G x = 4 ∧ cd G y = 4 ∧ 6 ≤ cd G z
    · rw [ite_eq_left hc, ite_eq_left ⟨h2', by rw [he]; simpa using ⟨hc.1, hc.2.1⟩, hc.2.2⟩]
      push_cast; ring
    · rw [ite_eq_right hc, ite_eq_right fun h => hc ?_]
      · simp
      · have := h.2.1; rw [he] at this
        exact ⟨this x (by simp), this y (by simp), h.2.2⟩
  have cL : ¬ recL (G := G) I z := fun h => by have := h.1; omega
  have hcost : cost G I z * 2520000 = ((circB (cd G z) (cd G x) (cd G y) : ℤ) : ℝ) +
      (circD (cd G z) (cd G x) (cd G y) : ℤ) + (recv (cd G z) (cd G x) : ℤ) +
      (recv (cd G z) (cd G y) : ℤ) +
      (if z ∈ pairL G I ∧ Special G I z then 1200 else 0) * 2520000 := by
    unfold cost
    rw [← cP, ← cT, ite_eq_left h2, ite_eq_right cL, he, sum_pair hxy]
    unfold recv
    push_cast; ring
  have hbase : ((base (cd G z) (cd G x) (pc G I x) (cd G y) (pc G I y) : ℤ) : ℝ) =
      2520000 * (hitR G I x + hitR G I y - 100000 * betaR (cd G z) - cost G I z +
        (if z ∈ pairL G I ∧ Special G I z then 1200 else 0)) := by
    unfold base
    push_cast
    rw [ex, ey, ez]
    linarith
  have hsum : ∑ w ∈ sel G I z, hitR G I w = hitR G I x + hitR G I y := by rw [he, sum_pair hxy]
  have inc0 := income_nonneg (G := G) I z
  have hflag : Flag G I z ↔ cd G x < cd G z ∨ cd G y < cd G z := by
    unfold Flag; rw [he]; simp [card_pair hxy]
  have hpair : z ∈ pairL G I ↔ mm (cd G z) ≤ cd G x ∧ mm (cd G z) ≤ cd G y := by
    rw [mem_pairL, he]; simp [card_pair hxy]
  have ho : (((sel G I z).card - 1 : ℕ) : ℝ) * ord (cd G z) = ord (cd G z) := by rw [h2]; simp
  unfold okPair at ok
  rw [hsum]
  by_cases hf : cd G x < cd G z ∨ cd G y < cd G z
  · rw [ite_eq_left hf, decide_eq_true_eq] at ok
    have hns : ¬ (z ∈ pairL G I ∧ Special G I z) := by
      rintro ⟨h, h'⟩
      have h4 := h'.1
      have h := hpair.1 h
      rw [h4] at h hf
      have : mm 4 = 6 := rfl
      omega
    rw [ite_eq_right hns, add_zero] at hbase
    have ok' : (2520000 * (flg (cd G z) : ℝ)) ≤
        (base (cd G z) (cd G x) (pc G I x) (cd G y) (pc G I y) : ℤ) := by exact_mod_cast ok
    rw [hbase] at ok'
    unfold rho
    rw [ite_eq_left (hflag.2 hf)]
    linarith
  · rw [ite_eq_right hf] at ok
    unfold rho
    rw [ite_eq_right (fun h => hf (hflag.1 h)), ho]
    by_cases hp : mm (cd G z) ≤ cd G x ∧ mm (cd G z) ≤ cd G y
    · rw [ite_eq_left hp, Bool.and_eq_true] at ok
      obtain ⟨ok1, ok2⟩ := ok
      have hpl := hpair.2 hp
      have hnt : z ∉ tripL G I := fun h => by have := (mem_tripL.1 h).1; omega
      have hinc : income G I z = (pw G I z : ℝ) / 1000 *
          (min (tq (cd G x) (pc G I x)) (tq (cd G y) (pc G I y)) : ℕ) +
          (((pc G I x - ov G I z x : ℕ) : ℝ) * tr (cd G x) (cd G z) +
            ((pc G I y - ov G I z y : ℕ) : ℝ) * tr (cd G y) (cd G z)) := by
        unfold income
        rw [ite_eq_left hpl, ite_eq_right hnt, ite_eq_right hnt, ite_eq_left h2,
          low_pair he (val_le hD x).2.2.1, he, sum_pair hxy, card_priv_sdiff, card_priv_sdiff]
        simp only [qv]; ring
      by_cases hsp : Special G I z
      · rw [ite_eq_left ⟨hpl, hsp⟩] at hbase
        have hpw : pw G I z = 1000 := ite_eq_left hsp
        obtain ⟨h4, _, u, v, hu, hv, hvs, _⟩ := hsp
        have ov0 (w : V) (hw : w ∈ sel G I z) : ov G I z w = 0 := by
          refine card_eq_zero.2 (eq_empty_of_forall_notMem fun a ha => ?_)
          obtain ⟨ha, haz⟩ := mem_inter.1 ha
          have ha' := mem_priv.1 ha
          have : a ∈ spare G I z := mem_sdiff.2 ⟨haz, fun h => by
            have := sel_empty_of_mem hI (mem_sel.1 h).1
            rw [ha'] at this; exact (singleton_nonempty w).ne_empty this⟩
          rw [hu, mem_singleton] at this
          rw [this, hv] at ha'
          exact hvs (singleton_injective ha' ▸ hw)
        rw [h4] at ok2 hbase hinc ⊢
        have ok2 := of_decide_eq_true ((Bool.or_eq_true_iff.1 ok2).resolve_left (by decide))
        have ok' : (2520000 * (ord 4 : ℝ) + 2520000 * 1200) ≤
            ((base 4 (cd G x) (pc G I x) (cd G y) (pc G I y) : ℤ) : ℝ) +
            2520000 * ((pc G I x - 0 : ℕ) * tr (cd G x) 4 + (pc G I y - 0 : ℕ) * tr (cd G y) 4) +
            2520000 * (min (tq (cd G x) (pc G I x)) (tq (cd G y) (pc G I y)) : ℕ) := by
          unfold lab at ok2; exact_mod_cast ok2
        rw [hbase] at ok'
        rw [hinc, hpw, ov0 x hx, ov0 y hy]
        linarith
      · rw [ite_eq_right fun h => hsp h.2, add_zero] at hbase
        have hcount := spare_count hI hD (S := {z}) (singleton_subset_iff.2 hpl)
          (mem_singleton_self z) hxy
        have ux : ov G I z x ≤ pc G I x := card_le_card inter_subset_left
        have uy : ov G I z y ≤ pc G I y := card_le_card inter_subset_left
        simp only [List.all_eq_true, List.mem_range] at ok1
        have ok1 := ok1 _ (Nat.lt_succ_of_le ux) _ (Nat.lt_succ_of_le uy)
        rw [ite_eq_left (by omega), decide_eq_true_eq] at ok1
        have hpw : pw G I z = wt (cd G z) (ov G I z x + ov G I z y)
            ((cd G z - 2 - ov G I z x) * (cd G z - 2 - ov G I z y)) := by
          unfold pw
          rw [ite_eq_right hsp, he, sum_pair hxy, prod_pair hxy]
        rw [← hpw] at ok1
        have ok' : (2520000 * (ord (cd G z) : ℝ)) ≤
            ((base (cd G z) (cd G x) (pc G I x) (cd G y) (pc G I y) : ℤ) : ℝ) +
            2520000 * ((pc G I x - ov G I z x : ℕ) * tr (cd G x) (cd G z) +
              (pc G I y - ov G I z y : ℕ) * tr (cd G y) (cd G z)) +
            2520 * ((min (tq (cd G x) (pc G I x)) (tq (cd G y) (pc G I y)) : ℕ) * pw G I z) := by
          unfold lab at ok1; exact_mod_cast ok1
        rw [hbase] at ok'
        rw [hinc]
        linarith
    · rw [ite_eq_right hp, decide_eq_true_eq] at ok
      rw [ite_eq_right fun h => hp (hpair.1 h.1), add_zero] at hbase
      have ok' : (2520000 * (ord (cd G z) : ℝ)) ≤
          (base (cd G z) (cd G x) (pc G I x) (cd G y) (pc G I y) : ℤ) := by exact_mod_cast ok
      rw [hbase] at ok'
      linarith

/-- At least three selected neighbours. -/
theorem local_many (hD : ∀ v, cd G v ≤ 10) {I : Finset V} {z : V}
    (h3 : 3 ≤ (sel G I z).card) : rho G I z + 100000 * betaR (cd G z) + cost G I z ≤
      ∑ x ∈ sel G I z, hitR G I x + income G I z := by
  have hs : (sel G I z).card + 1 ≤ cd G z := by
    rw [cd_eq]; exact Nat.succ_le_succ (card_le_card (sel_sub I z))
  have hs10 := hD z
  have ez := betaR_scaled (by omega : 2 ≤ cd G z) (hD z)
  have inc0 := income_nonneg (G := G) I z
  have hr : rho G I z = (((sel G I z).card - 1 : ℕ) : ℝ) * ord (cd G z) :=
    ite_eq_right fun h => by have := h.1; omega
  have hlow : ∀ x ∈ sel G I z, 7202 ≤ hitR G I x ∧ (cd G x ≤ 5 → 17000 ≤ hitR G I x) ∧
      (cd G x = 4 → 24375 ≤ hitR G I x) := by
    intro x hx
    have e := hitR_eq hD hx (by omega)
    have p := pc_lt' hx (by omega)
    obtain ⟨a, b, c⟩ := hit_low (by omega) (hD x) p
    have a' : (2520000 * 7202 : ℝ) ≤ (hit (cd G x) (pc G I x) : ℤ) := by exact_mod_cast a
    refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
    · have b' : (2520000 * 17000 : ℝ) ≤ (hit (cd G x) (pc G I x) : ℤ) := by exact_mod_cast b h
      linarith
    · have c' : (2520000 * 24375 : ℝ) ≤ (hit (cd G x) (pc G I x) : ℤ) := by exact_mod_cast c h
      linarith
  have hcost : cost G I z = recT G I z * (551 / 1000) +
      (if recL (G := G) I z then 4176 else 0) := by
    unfold cost
    have h2 : ¬ (sel G I z).card = 2 := by omega
    rw [ite_eq_right h2, ite_eq_right (fun h : z ∈ pairL G I ∧ Special G I z => h2 (mem_pairL.1 h.1).1)]
    unfold recP
    rw [ite_eq_right fun h => h2 h.1]
    simp
  have one (w : V) (hw : w ∈ sel G I z) (A : ℝ) (hA : A ≤ hitR G I w) :
      A + (((sel G I z).card : ℝ) - 1) * 7202 ≤ ∑ x ∈ sel G I z, hitR G I x := by
    rw [← add_sum_erase _ _ hw]
    refine add_le_add hA ?_
    have := card_nsmul_le_sum ((sel G I z).erase w) (hitR G I) 7202
      fun x hx => (hlow x (mem_of_mem_erase hx)).1
    rw [nsmul_eq_mul, card_erase_of_mem hw, Nat.cast_sub (by omega)] at this
    simpa using this
  have hn : (3 : ℝ) ≤ (sel G I z).card := by exact_mod_cast h3
  have hn1 : (((sel G I z).card - 1 : ℕ) : ℝ) = (sel G I z).card - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  by_cases ht : z ∈ tripL G I
  · obtain ⟨t1, t2, t3⟩ := mem_tripL.1 ht
    obtain ⟨x, y, w, hxy, hxw, hyw, he⟩ := card_eq_three.1 t1
    have hx : x ∈ sel G I z := by rw [he]; simp
    have hy : y ∈ sel G I z := by rw [he]; simp
    have hw : w ∈ sel G I z := by rw [he]; simp
    have ok := okTrip_true (t3 x hx) (hD x) (pc_lt' hx (by omega)) (t3 y hy) (hD y)
      (pc_lt' hy (by omega)) (t3 w hw) (hD w) (pc_lt' hw (by omega))
    unfold okTrip at ok
    rw [decide_eq_true_eq] at ok
    have ok' : (2520000 * 236 : ℝ) ≤ ((hit (cd G x) (pc G I x) : ℤ) : ℝ) +
        (hit (cd G y) (pc G I y) : ℤ) + (hit (cd G w) (pc G I w) : ℤ) - (beta 4 : ℤ) +
        2520000 * ((min (tt (cd G x) (pc G I x)) (min (tt (cd G y) (pc G I y))
          (tt (cd G w) (pc G I w))) : ℕ) + 1200 * ((if pc G I x = 8 then 1 else 0) +
          (if pc G I y = 8 then 1 else 0) + if pc G I w = 8 then 1 else 0)) := by
      exact_mod_cast ok
    have hsum : ∀ f : V → ℝ, ∑ a ∈ sel G I z, f a = f x + f y + f w := fun f => by
      rw [he, sum_insert (by simp [hxy, hxw]), sum_pair hyw]; ring
    have hleaf : ((leaf (G := G) I z).card : ℝ) = (if pc G I x = 8 then 1 else 0) +
        (if pc G I y = 8 then 1 else 0) + if pc G I w = 8 then 1 else 0 := by
      have key (a : V) (ha : a ∈ sel G I z) :
          (if cd G a = 10 ∧ pc G I a = 8 then (1 : ℝ) else 0) = if pc G I a = 8 then 1 else 0 := by
        have p := pc_lt' ha (by omega)
        have := hD a
        by_cases h : pc G I a = 8
        · rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2]
      unfold leaf
      rw [card_filter]
      push_cast
      rw [hsum, key x hx, key y hy, key w hw]
    have hinc : income G I z = (min (tt (cd G x) (pc G I x)) (min (tt (cd G y) (pc G I y))
        (tt (cd G w) (pc G I w))) : ℕ) + (leaf (G := G) I z).card * 1200 := by
      unfold income
      rw [ite_eq_left ht, ite_eq_left ht, low_trip he (val_le hD x).2.2.2]
      rw [ite_eq_right (fun h => by have := (mem_pairL.1 h).1; omega),
        ite_eq_right (by omega : ¬ (sel G I z).card = 2)]
      simp only [tv]; ring
    have hc0 : cost G I z = 0 := by
      rw [hcost, ite_eq_right fun h => by have := h.2.1; omega]
      unfold recT
      rw [ite_eq_right fun h => by have := h.2.2; omega]
      simp
    rw [t2] at ez
    rw [hitR_eq hD hx (by omega), hitR_eq hD hy (by omega), hitR_eq hD hw (by omega), ez] at ok'
    rw [hr, hc0, hinc, hleaf, hsum, t1, t2]
    have : (ord 4 : ℝ) = 118 := by norm_num [ord]
    rw [this, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]
    linarith
  · -- the general case
    have hT : (recT G I z : ℝ) ≤ 3750 ∧
        ((recT G I z : ℝ) = 0 ∨ 6 ≤ cd G z ∧ ∀ h ∈ sel G I z, cd G h = 4) := by
      refine ⟨by exact_mod_cast recT_le hD I z, ?_⟩
      unfold recT
      split_ifs with h
      · exact Or.inr ⟨h.2.2, h.2.1⟩
      · left; simp
    obtain ⟨w0, hw0⟩ := card_pos.1 (by omega : 0 < (sel G I z).card)
    have g0 := one w0 hw0 _ (hlow w0 hw0).1
    have hbeta (s : ℕ) (h : cd G z = s) (h5 : 4 ≤ s) : betaR (cd G z) = 1 / s := by
      rw [h, betaR, ite_eq_right (by omega)]
    rw [hr, hcost, hn1]
    set n : ℝ := ((sel G I z).card : ℝ) with hndef
    rcases Nat.lt_or_ge (cd G z) 5 with h4 | h5
    · have h4 : cd G z = 4 := by omega
      have hc : (sel G I z).card = 3 := by omega
      have : ∃ w ∈ sel G I z, cd G w ≤ 5 := by
        by_contra hcon
        push Not at hcon
        exact ht (mem_tripL.2 ⟨hc, h4, fun x hx => hcon x hx⟩)
      obtain ⟨w, hw, hw5⟩ := this
      have g := one w hw _ ((hlow w hw).2.1 hw5)
      have hT0 : (recT G I z : ℝ) = 0 := hT.2.resolve_right fun h => by have := h.1; omega
      rw [hT0, ite_eq_right fun h => by have := h.2.1; omega, hbeta 4 h4 le_rfl, h4]
      have hn3 : n = 3 := by rw [hndef, hc]; norm_num
      have : (ord 4 : ℝ) = 118 := by norm_num [ord]
      rw [this]
      rw [hn3] at g
      rw [hn3]
      norm_num at g ⊢
      linarith
    · have hord : (ord (cd G z) : ℝ) ≤ 4400 := by
        generalize cd G z = s at h5 hs10
        interval_cases s <;> norm_num [ord]
      have hbet : 100000 * betaR (cd G z) ≤ 20000 := by
        rw [hbeta _ rfl (by omega)]
        have : (5 : ℝ) ≤ cd G z := by exact_mod_cast h5
        rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
      have o1 : (n - 1) * (ord (cd G z) : ℝ) ≤ (n - 1) * 4400 :=
        mul_le_mul_of_nonneg_left hord (by linarith)
      rcases hT.2 with hT0 | hT4
      · rw [hT0]
        by_cases hL : recL (G := G) I z
        · obtain ⟨l1, l2, w, hw, hw4⟩ := hL
          have g := one w hw _ ((hlow w hw).2.2 hw4)
          rw [ite_eq_left ⟨l1, l2, w, hw, hw4⟩, hbeta 10 l2 (by omega)]
          have hn3 : n = 3 := by rw [hndef, l1]; norm_num
          rw [hn3] at g
          rw [hn3] at o1 ⊢
          norm_num at g o1 ⊢
          linarith
        · rw [ite_eq_right hL]
          have key : (n - 1) * (ord (cd G z) : ℝ) + 100000 * betaR (cd G z) ≤
              7202 + (n - 1) * 7202 := by
            rw [hbeta _ rfl (by omega)]
            generalize cd G z = s at h5 hs10
            interval_cases s <;> norm_num [ord] <;> linarith
          linarith
      · have g : n * 24375 ≤ ∑ x ∈ sel G I z, hitR G I x := by
          have := card_nsmul_le_sum (sel G I z) (hitR G I) 24375
            fun x hx => (hlow x hx).2.2 (hT4.2 x hx)
          rwa [nsmul_eq_mul] at this
        have := hT.1
        split_ifs <;> linarith

end FixedSize.Nine
