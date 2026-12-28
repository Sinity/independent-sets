import FixedNine.Balance
import FixedSize.Reduce

/-!
# The overlap inequality for closed degrees at most ten
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.Nine

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem card_multi {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {x : V} (hx : x ∈ I) :
    (multi G I x).card + pc G I x + 1 = cd G x := by
  have h1 : priv G I x = (nbo G x).filter (fun y => ¬ 2 ≤ (sel G I y).card) := by
    ext y
    rw [mem_priv, mem_filter, mem_nbo]
    constructor
    · intro h
      exact ⟨(priv_adj (mem_priv.2 h)).2.symm, by rw [h, card_singleton]; omega⟩
    · rintro ⟨h, h2⟩
      have hxy : x ∈ sel G I y := mem_sel.2 ⟨hx, h.symm⟩
      exact (eq_of_subset_of_card_le (singleton_subset_iff.2 hxy)
        (by rw [card_singleton]; omega)).symm
  have := card_filter_add_card_filter_not (s := nbo G x) (fun y => 2 ≤ (sel G I y).card)
  rw [pc, h1, multi, this, cd_eq]

/-- All payments of a selected vertex, distributed over its neighbours with several hits. -/
theorem account (hD : ∀ v, cd G v ≤ 10) {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) :
    ∑ x ∈ I, ((qv G I x + tv G I x : ℕ) : ℝ) =
      ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), ∑ x ∈ sel G I z,
        ((qv G I x + tv G I x : ℕ) : ℝ) / ((cd G x : ℝ) - 1 - pc G I x) := by
  have sw : ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), ∑ x ∈ sel G I z,
        ((qv G I x + tv G I x : ℕ) : ℝ) / ((cd G x : ℝ) - 1 - pc G I x) =
      ∑ x ∈ I, ∑ _z ∈ multi G I x,
        ((qv G I x + tv G I x : ℕ) : ℝ) / ((cd G x : ℝ) - 1 - pc G I x) := by
    refine sum_comm' fun z x => ?_
    rw [mem_multi, mem_filter, mem_sel]
    simp only [mem_univ, true_and, G.adj_comm z x]
    tauto
  rw [sw]
  refine sum_congr rfl fun x hx => ?_
  have hc := card_multi hI hx
  have hc' : ((multi G I x).card : ℝ) = (cd G x : ℝ) - 1 - pc G I x := by
    rw [← hc]; push_cast; ring
  rw [sum_const, nsmul_eq_mul, ← hc']
  rcases Nat.eq_zero_or_pos (multi G I x).card with h0 | h0
  · have hp : pc G I x = cd G x - 1 := by omega
    have := private_zero (cd G x) (mem_range.2 (by have := hD x; omega))
    unfold qv tv
    rw [hp, this.1, this.2]; simp
  · have : ((multi G I x).card : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

section

variable (hD : ∀ v, cd G v ≤ 10) {k : ℕ} (hk : 100 ≤ k)
include hD hk

/-- All payments together. -/
theorem all_pay : ∑ I ∈ ind G k, bb G k I * (∑ z, income G I z -
      ∑ x ∈ I, ((qv G I x + tv G I x : ℕ) : ℝ)) ≤ ∑ I ∈ ind G k, bb G k I * ∑ z, cost G I z := by
  have p1 := pairs_pay hD hk
  have p2 := trips_pay hD hk
  have p3 := switch_pay hD hk
  have p4 := leaf_pay hD hk
  have p5 := clique_pay (k := k) hD
  have hin (I : Finset V) : bb G k I * (∑ z, income G I z -
      ∑ x ∈ I, ((qv G I x + tv G I x : ℕ) : ℝ)) =
      bb G k I * (∑ z ∈ pairL G I, (pw G I z : ℝ) / 1000 * low G 21429 (qv G I) I z -
        ∑ x ∈ I, (qv G I x : ℝ)) +
      bb G k I * (∑ z ∈ tripL G I, (1 : ℝ) * low G 3750 (tv G I) I z - ∑ x ∈ I, (tv G I x : ℝ)) +
      (∑ z ∈ univ.filter (fun z => (sel G I z).card = 2), ∑ x ∈ sel G I z,
        ∑ _v ∈ priv G I x \ nbo G z, bb G k I * tr (cd G x) (cd G z)) +
      ((∑ z ∈ tripL G I, ∑ _u ∈ (leaf (G := G) I z).filter (fun u => ¬ Cl (G := G) I u),
        bb G k I * 1200) +
      ∑ z ∈ tripL G I, ∑ _u ∈ (leaf (G := G) I z).filter (fun u => Cl (G := G) I u),
        bb G k I * 1200) := by
    have e3 : ∑ z ∈ univ.filter (fun z => (sel G I z).card = 2), ∑ x ∈ sel G I z,
        ∑ _v ∈ priv G I x \ nbo G z, bb G k I * (tr (cd G x) (cd G z) : ℝ) =
        bb G k I * ∑ z, if (sel G I z).card = 2 then ∑ x ∈ sel G I z,
          ((priv G I x \ nbo G z).card : ℝ) * tr (cd G x) (cd G z) else 0 := by
      rw [← sum_filter, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_const, nsmul_eq_mul]; ring
    have e4 : (∑ z ∈ tripL G I, ∑ _u ∈ (leaf (G := G) I z).filter (fun u => ¬ Cl (G := G) I u),
        bb G k I * 1200) +
      ∑ z ∈ tripL G I, ∑ _u ∈ (leaf (G := G) I z).filter (fun u => Cl (G := G) I u),
        bb G k I * 1200 =
        bb G k I * ∑ z, if z ∈ tripL G I then ((leaf (G := G) I z).card : ℝ) * 1200 else 0 := by
      rw [← sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [add_comm, sum_filter_add_sum_filter_not, sum_const, nsmul_eq_mul]; ring
    rw [e3, e4]
    unfold income
    simp only [sum_add_distrib, Nat.cast_add, one_mul]
    rw [← sum_filter, ← sum_filter (p := fun z => z ∈ tripL G I), filter_mem_eq_inter,
      filter_mem_eq_inter, univ_inter, univ_inter]
    ring
  have hout (I : Finset V) : bb G k I * ∑ z, cost G I z =
      (∑ x, recP G I x * (551 / 1000 * bb G k I)) + (∑ x, recT G I x * (551 / 1000 * bb G k I)) +
      (∑ x ∈ univ.filter (fun x => (sel G I x).card = 2), ∑ z ∈ sel G I x,
        ((cd G z - 2 : ℕ) : ℝ) * (1102 / 1000 * bb G k I * tr (cd G x) (cd G z))) +
      (∑ _u ∈ univ.filter (fun u => recL (G := G) I u),
        ((3 : ℕ) : ℝ) * (116 / 100 * bb G k I * 1200)) +
      ∑ _z ∈ univ.filter (fun z => z ∈ pairL G I ∧ Special G I z),
        ((1 : ℕ) : ℝ) * (bb G k I * 1200) := by
    unfold cost
    simp only [sum_add_distrib, mul_add, sum_filter]
    rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum]
    congr 1; congr 1; congr 1; congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
    · refine sum_congr rfl fun z _ => ?_
      split_ifs
      · rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      · simp
    · refine sum_congr rfl fun z _ => ?_
      split_ifs
      · push_cast; ring
      · simp
    · refine sum_congr rfl fun z _ => ?_
      split_ifs
      · push_cast; ring
      · simp
  have tot := add_le_add (add_le_add (add_le_add p1 p2) p3) (add_le_add p4 p5)
  simp only [← sum_add_distrib] at tot
  refine (sum_congr rfl fun I _ => ?_).trans_le (tot.trans (sum_congr rfl fun I _ => ?_).le)
  · rw [hin]; simp only [sum_add_distrib]
  · rw [hout]; simp only [sum_add_distrib]; ring

/-- The balance at zero. -/
theorem balance : ∑ I ∈ ind G k, bb G k I * ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
      rho G I z / 100000 ≤
    ∑ I ∈ ind G k, bb G k I * ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
      (∑ x ∈ sel G I z, betaR (cd G x) - betaR (cd G z)) := by
  have pay := all_pay hD hk
  have loc : ∀ I ∈ ind G k, ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), rho G I z +
      ∑ z, cost G I z ≤ 100000 * ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
        (∑ x ∈ sel G I z, betaR (cd G x) - betaR (cd G z)) +
        (∑ z, income G I z - ∑ x ∈ I, ((qv G I x + tv G I x : ℕ) : ℝ)) := by
    intro I hI
    have z1 (z : V) (h : ¬ 2 ≤ (sel G I z).card) : income G I z = 0 ∧ cost G I z = 0 := by
      have a1 : z ∉ pairL G I := fun h' => h (mem_pairL.1 h').1.ge
      have a2 : z ∉ tripL G I := fun h' => h (by rw [(mem_tripL.1 h').1]; omega)
      have a3 : ¬ (sel G I z).card = 2 := fun h' => h h'.ge
      constructor
      · unfold income; rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a2, ite_eq_right a3]
        simp
      · unfold cost recP recT
        rw [ite_eq_right (fun h' => a3 h'.1), ite_eq_right (fun h' => h h'.1), ite_eq_right a3,
          ite_eq_right (fun h' : recL (G := G) I z => h (by rw [h'.1]; omega)),
          ite_eq_right (fun h' : z ∈ pairL G I ∧ Special G I z => a1 h'.1)]
        simp
    have e1 : ∑ z, cost G I z = ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), cost G I z := by
      rw [sum_filter]
      exact sum_congr rfl fun z _ => by split_ifs with h; exacts [rfl, (z1 z h).2]
    have e2 : ∑ z, income G I z =
        ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), income G I z := by
      rw [sum_filter]
      exact sum_congr rfl fun z _ => by split_ifs with h; exacts [rfl, (z1 z h).1]
    rw [e1, e2, account hD hI, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have h2 := (mem_filter.1 hz).2
    have l : rho G I z + 100000 * betaR (cd G z) + cost G I z ≤
        ∑ x ∈ sel G I z, hitR G I x + income G I z := by
      rcases h2.eq_or_lt with h | h
      · exact local_two hD hI h.symm
      · exact local_many hD h
    unfold hitR at l
    rw [sum_sub_distrib, ← mul_sum] at l
    linarith
  have s := sum_le_sum fun I hI => mul_le_mul_of_nonneg_left (loc I hI) (bb_pos (G := G) k I).le
  simp only [mul_add, sum_add_distrib] at s
  have r1 : ∑ I ∈ ind G k, bb G k I * ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
      rho G I z / 100000 = 1 / 100000 * ∑ I ∈ ind G k, bb G k I *
        ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), rho G I z := by
    rw [mul_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [← sum_div]; ring
  have r2 : ∑ I ∈ ind G k, bb G k I * (100000 *
      ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
        (∑ x ∈ sel G I z, betaR (cd G x) - betaR (cd G z))) = 100000 * ∑ I ∈ ind G k, bb G k I *
        ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
          (∑ x ∈ sel G I z, betaR (cd G x) - betaR (cd G z)) := by
    rw [mul_sum]
    exact sum_congr rfl fun I _ => by ring
  rw [r1]
  rw [r2] at s
  linarith

end

/-! ### All ratios -/

/-- Growth of the reserve with the ratio. -/
def sg (s : ℕ) (c : ℝ) : ℝ := 1 / 30 * (1 - ((s : ℝ) - 3) * (10 - s) / (s * (s + c)))

theorem split_term {i c : ℝ} (hi : 0 < i) (hc : 0 ≤ c) : Lz c * (1 / (c + i)) =
    1 / i + c / 30 + c / 30 * ((i - 3) * (10 - i) / (i * (i + c))) + c / 15 * (1 / (c + i)) := by
  have : 0 < c + i := by linarith
  have : 0 < i + c := by linarith
  unfold Lz
  field_simp
  ring

theorem extra_nonneg {s : ℕ} (h3 : 3 ≤ s) (h10 : s ≤ 10) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ ((s : ℝ) - 3) * (10 - s) / (s * (s + c)) := by
  have a : (3 : ℝ) ≤ s := by exact_mod_cast h3
  have b : (s : ℝ) ≤ 10 := by exact_mod_cast h10
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem term_low {i : ℕ} (h2 : 2 ≤ i) (h10 : i ≤ 10) {c : ℝ} (hc : 0 ≤ c) :
    betaR i + c / 30 + c / 15 * (1 / (c + i)) ≤ Lz c * (1 / (c + i)) := by
  rw [split_term (by exact_mod_cast (by omega : 0 < i)) hc]
  rcases h2.eq_or_lt with rfl | h
  · unfold betaR
    rw [ite_eq_left rfl]
    have : c / 30 * ((((2 : ℕ) : ℝ) - 3) * (10 - (2 : ℕ)) / ((2 : ℕ) * ((2 : ℕ) + c))) =
        -(4 / 30) * (c / (2 + c)) := by push_cast; field_simp; ring
    rw [this]
    have : c / (2 + c) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    push_cast
    linarith
  · unfold betaR
    rw [ite_eq_right (by omega)]
    have := mul_nonneg (by linarith : 0 ≤ c / 30) (extra_nonneg h h10 hc)
    linarith

theorem gain_low (hD : ∀ v, cd G v ≤ 10) {k : ℕ} {I : Finset V} {z : V}
    (h2 : 2 ≤ (sel G I z).card) :
    (∑ x ∈ sel G I z, betaR (cd G x) - betaR (cd G z)) +
      (((sel G I z).card - 1 : ℕ) : ℝ) * (ratio G k I * sg (cd G z) (ratio G k I)) +
      ratio G k I / 15 * gainAt G k I z ≤ Lz (ratio G k I) * gainAt G k I z := by
  have hc := ratio_nonneg (G := G) k I
  set c := ratio G k I with hcdef
  have hs : (sel G I z).card + 1 ≤ cd G z := by
    rw [cd_eq]; exact Nat.succ_le_succ (card_le_card (sel_sub I z))
  have hg : gainAt G k I z = ∑ a ∈ sel G I z, 1 / (c + cd G a) - 1 / (c + cd G z) := ite_eq_left h2
  have hits : ∑ x ∈ sel G I z, (betaR (cd G x) + c / 30 + c / 15 * (1 / (c + cd G x))) ≤
      ∑ x ∈ sel G I z, Lz c * (1 / (c + cd G x)) := by
    refine sum_le_sum fun x hx => term_low ?_ (hD x) hc
    rw [cd_eq]
    exact Nat.succ_le_succ (card_pos.2 ⟨z, mem_nbo.2 (mem_sel.1 hx).2.symm⟩)
  have hz := split_term (i := (cd G z : ℝ)) (by exact_mod_cast (by omega : 0 < cd G z)) hc
  have hb : betaR (cd G z) = 1 / (cd G z : ℝ) := ite_eq_right (by omega)
  have T := extra_nonneg (by omega) (hD z) hc
  set t := ((cd G z : ℝ) - 3) * (10 - cd G z) / (cd G z * (cd G z + c)) with ht
  have hsg : sg (cd G z) c = 1 / 30 * (1 - t) := rfl
  have hn : (2 : ℝ) ≤ (sel G I z).card := by exact_mod_cast h2
  have hn1 : (((sel G I z).card - 1 : ℕ) : ℝ) = (sel G I z).card - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum] at hits
  rw [hg, hsg, hn1, hb, mul_sub (Lz c), hz]
  set n : ℝ := ((sel G I z).card : ℝ)
  have : 0 ≤ (n - 2) * (c * t) := mul_nonneg (by linarith) (mul_nonneg hc T)
  nlinarith

/-- **The overlap inequality** with all reserves. -/
theorem overlap_strong (hD : ∀ v, cd G v ≤ 10) {k : ℕ} (hk : 100 ≤ k) :
    ∑ I ∈ ind G k, bb G k I * ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
      (rho G I z / 100000 +
        (((sel G I z).card - 1 : ℕ) : ℝ) * (ratio G k I * sg (cd G z) (ratio G k I)) +
        ratio G k I / 15 * gainAt G k I z) ≤ ∑ I ∈ ind G k, ∑ z, gainAt G k I z := by
  have b := balance hD hk
  have g : ∀ I ∈ ind G k, bb G k I * ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card),
      ((∑ x ∈ sel G I z, betaR (cd G x) - betaR (cd G z)) +
        (((sel G I z).card - 1 : ℕ) : ℝ) * (ratio G k I * sg (cd G z) (ratio G k I)) +
        ratio G k I / 15 * gainAt G k I z) ≤ ∑ z, gainAt G k I z := by
    intro I _
    have e : ∑ z, gainAt G k I z =
        ∑ z ∈ univ.filter (fun z => 2 ≤ (sel G I z).card), gainAt G k I z := by
      rw [sum_filter]
      exact sum_congr rfl fun z _ => by
        split_ifs with h
        · rfl
        · exact ite_eq_right h
    have p := Lz_pos (ratio_nonneg (G := G) k I)
    rw [e, bb, one_div, inv_mul_le_iff₀ p, mul_sum]
    exact sum_le_sum fun z hz => gain_low hD (mem_filter.1 hz).2
  have g' := sum_le_sum g
  simp only [sum_add_distrib, mul_add] at g' ⊢
  linarith

/-- Lower bound for the gain per unit of excess. -/
theorem gain_excess (hD : ∀ v, cd G v ≤ 10) {k : ℕ} {I : Finset V} {z : V}
    (h2 : 2 ≤ (sel G I z).card) :
    (((sel G I z).card - 1 : ℕ) : ℝ) * (2 / (ratio G k I + 10) - 1 / (ratio G k I + cd G z)) ≤
      gainAt G k I z := by
  have hc := ratio_nonneg (G := G) k I
  set c := ratio G k I
  have hg : gainAt G k I z = ∑ a ∈ sel G I z, 1 / (c + cd G a) - 1 / (c + cd G z) := ite_eq_left h2
  have pos (v : V) : (0 : ℝ) < cd G v := Nat.cast_pos.2 (cd_pos v)
  have b (v : V) : 1 / (c + 10) ≤ 1 / (c + cd G v) :=
    one_div_le_one_div_of_le (by have := pos v; linarith)
      (by have : (cd G v : ℝ) ≤ 10 := by exact_mod_cast hD v
          linarith)
  have low := card_nsmul_le_sum (sel G I z) (fun a => 1 / (c + (cd G a : ℝ))) (1 / (c + 10))
    fun x _ => b x
  rw [nsmul_eq_mul] at low
  have hn : (2 : ℝ) ≤ (sel G I z).card := by exact_mod_cast h2
  rw [hg, Nat.cast_sub (by omega : 1 ≤ (sel G I z).card), Nat.cast_one,
    show (2 : ℝ) / (c + 10) = 2 * (1 / (c + 10)) by ring]
  have := mul_nonneg (by linarith : 0 ≤ ((sel G I z).card : ℝ) - 2) (sub_nonneg.2 (b z))
  nlinarith

theorem rho_low (hD : ∀ v, cd G v ≤ 10) {I : Finset V} {z : V} (h2 : 2 ≤ (sel G I z).card) :
    (((sel G I z).card - 1 : ℕ) : ℝ) * 118 ≤ rho G I z := by
  have hs : 3 ≤ cd G z := by
    have := card_le_card (sel_sub (G := G) I z)
    rw [cd_eq]; omega
  have := hD z
  unfold rho
  split_ifs with h
  · rw [h.1]
    generalize cd G z = s at hs this
    interval_cases s <;> norm_num [flg]
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    generalize cd G z = s at hs this
    interval_cases s <;> norm_num [ord]

end FixedSize.Nine
