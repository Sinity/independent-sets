import FixedSize.Main
import FixedSize.Transfer

/-!
# Graphs with two degrees

`two_degrees`: the comparison holds at every size, and for every order, if the closed degrees of `G`
take at most two values and the larger is at most twice the smaller.
-/

open Finset DaviesKangOccupancy Polynomial
open scoped Classical

noncomputable section

namespace FixedSize

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

namespace TwoClass

/-- All exchanges arriving at one marked pair. -/
theorem row_le (T : V → Prop) {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 ≤ s) {I : Finset V}
    {v u y : V} (h : hit G I v = {u, y}) :
    ∑ j ∈ univ \ nb G v, rate T G k s I v u j ≤
      s * ((Fintype.card V : ℝ) - cd G v) + if T y then 0 else ((k : ℝ) - 2) * s * cd G y := by
  have k2 := k_cast hk
  have t0 : 0 ≤ ((k : ℝ) - 2) * s := mul_nonneg (by linarith) hs
  have c : ((univ \ nb G v).card : ℝ) = Fintype.card V - cd G v := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _), cd]
  unfold rate
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, c, mul_comm]
  refine add_le_add le_rfl ?_
  rw [h]
  split_ifs with hy
  · refine (sum_eq_zero fun j _ => ite_eq_right ?_).le
    rintro ⟨z, hz, h1, h2, _⟩
    rcases mem_insert.1 hz with rfl | hz
    · exact h1 rfl
    · exact h2 (mem_singleton.1 hz ▸ hy)
  · calc _ ≤ ∑ j ∈ univ \ nb G v, if j ∈ nb G y then ((k : ℝ) - 2) * s else 0 := by
          refine sum_le_sum fun j _ => ?_
          split_ifs with h1 h2 h2
          · exact le_rfl
          · obtain ⟨z, hz, h3, _, h4⟩ := h1
            rcases mem_insert.1 hz with rfl | hz
            · exact absurd rfl h3
            · exact absurd (mem_singleton.1 hz ▸ h4) h2
          · exact t0
          · exact le_rfl
      _ ≤ ∑ j, if j ∈ nb G y then ((k : ℝ) - 2) * s else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
            split_ifs; exacts [t0, le_rfl]
      _ = _ := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, cd, mul_comm]
          congr 3
          ext; simp

/-- Several hits with at least three, or a hit outside the class: the budget is enough. -/
theorem many {q r : ℕ} {c u w : ℝ} (hc : 0 ≤ c) (h1 : c ≤ u) (h3 : 3 ≤ q → 3 * c ≤ u) (huw : u ≤ w)
    (hw : w ≤ 2 * u) : (3 ≤ q + r → q * c ≤ q * u + r * w - u) ∧
      (1 ≤ r ∨ 3 ≤ q → q * c ≤ q * u + r * w - w) := by
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have a := mul_le_mul_of_nonneg_left h1 q0
  have b (hr : 1 ≤ r) : w ≤ r * w := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have d (hq : 3 ≤ q) : q * c ≤ q * u - 2 * u ∧ 0 ≤ (r : ℝ) * w := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (h3 hq) q0],
      mul_nonneg (Nat.cast_nonneg r) (by linarith)⟩
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos r with hr | hr
    · have := d (by omega); linarith
    · have := b hr; linarith
  · rintro (h | h)
    · have := b h; linarith
    · have := d h; linarith

variable (p : Par) (hk : 3 ≤ p.k) {A B : ℕ} (hA : p.a = A) (hB : p.b = B) (hAB : A < B)
  (hcd : ∀ v, cd G v = A ∨ cd G v = B)
  (vol : (Fintype.card V : ℝ) = p.a * p.m + p.b * p.n)
include hk hA hB hAB hcd vol

/-- The class of large closed degree. -/
def Tb (G : SimpleGraph V) (B : ℕ) (v : V) : Prop := cd G v = B

omit hk hA vol in
theorem cd_real (v : V) : (cd G v : ℝ) = if Tb G B v then p.b else (A : ℝ) := by
  unfold Tb
  split_ifs with h
  · rw [h, hB]
  · rw [(hcd v).resolve_right h]

/-- **Every vertex can pay.** -/
theorem local_budget {U W : ℕ → ℝ} (w : p.Wts U W) {I : Finset V} (hI : I ∈ ind G p.k) (v : V) :
    dir (Tb G B) G (fun J => cst U W (hc (Tb G B) J) / p.d) I v + recv (Tb G B) G p.k p.s0 I v ≤
      if 2 ≤ (hit G I v).card then exv (G := G) (wt2 (Tb G B) U W I) I v else 0 := by
  set T := Tb G B with hT
  set h := hc T I with hh
  have hle : h ≤ p.k := hc_le T hI
  have cr := cd_real (G := G) p hB hAB hcd
  rw [← hT] at cr
  by_cases h2 : 2 ≤ (hit G I v).card
  swap
  · rw [ite_eq_right h2, dir, recv, ite_eq_right fun h => h2 h.1,
      ite_eq_right fun h => h2 (by rw [h.2])]
    simp
  rw [ite_eq_left h2]
  set q := ((hit G I v).filter T).card with hq
  set r := ((hit G I v).filter fun x => ¬ T x).card with hr
  have qr : q + r = (hit G I v).card := card_filter_add_card_filter_not _
  have qh : q ≤ h := card_le_card (filter_subset_filter _ inter_subset_left)
  set c := p.Co U W h with hc'
  have c0 : 0 ≤ c := Par.Co_nonneg h
  obtain ⟨u1, u2⟩ := w.U_half hk hle
  have c1 : c ≤ U h := w.Co_one hk hle
  have c2 (h2 : 2 ≤ q) : 2 * c ≤ U h := w.Co_two hk hle (h2.trans qh)
  have c3 (h3 : 3 ≤ q) : 3 * c ≤ U h := w.Co_three hk hle (h3.trans qh)
  have uw := w.UV h hle
  have w1 := w.V_ge h hle
  have sumw : ∑ x ∈ hit G I v, wt2 T U W I x = q * U h + r * W h := by
    rw [← sum_filter_add_sum_filter_not _ T, hq, hr, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const,
      ← sum_const]
    congr 1 <;> refine sum_congr rfl fun x hx => ?_
    · rw [wt2, ite_eq_left (mem_filter.1 hx).2]
    · rw [wt2, ite_eq_right (mem_filter.1 hx).2]
  have ex : exv (G := G) (wt2 T U W I) I v = q * U h + r * W h - wt2 T U W I v := by
    rw [exv, ite_eq_right fun e => by rw [e] at h2; simp at h2, sumw]
  have dq : dir T G (fun J => cst U W (hc T J) / p.d) I v = if Big T G I v then q * c else 0 := by
    unfold dir
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [hq, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    rw [cr, ite_eq_left (mem_filter.1 hx).2]
    rfl
  have dle : dir T G (fun J => cst U W (hc T J) / p.d) I v ≤ q * c := by
    rw [dq]; split_ifs; exacts [le_rfl, mul_nonneg (Nat.cast_nonneg _) c0]
  obtain ⟨m1, m2⟩ := many (q := q) (r := r) c0 c1 c3 uw u2
  rw [ex]
  by_cases hv : T v
  · have wv : wt2 T U W I v = U h := ite_eq_left hv
    rw [wv]
    by_cases h3 : (hit G I v).card = 2
    swap
    · rw [recv, ite_eq_right fun h => h3 h.2, add_zero]
      exact dle.trans (m1 (by omega))
    obtain ⟨u, y, huy, e⟩ := card_eq_two.1 h3
    have s0 : 0 ≤ p.s0 := Par.s0_nonneg
    have k2 : 2 ≤ p.k := by omega
    have R1 := row_le T k2 s0 e
    have R2 := row_le T k2 s0 (e.trans (pair_comm u y))
    rw [vol, cr v, ite_eq_left hv] at R1 R2
    have M1 := Par.mark_two (p := p) hk
    have M0 := w.mark_one hk hle
    rw [recv, ite_eq_left ⟨hv, h3⟩]
    by_cases a1 : T u <;> by_cases a2 : T y
    · have f : (hit G I v).filter (fun x => ¬ T x) = ∅ := by
        rw [e]; ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩ <;> contradiction
        · intro h; exact absurd h (notMem_empty z)
      have r0 : r = 0 := by rw [hr, f, card_empty]
      have q2 : q = 2 := by omega
      rw [f, sum_empty, add_zero]
      refine dle.trans ?_
      have := c2 q2.ge
      rw [q2, r0]; push_cast; linarith
    · have f : (hit G I v).filter (fun x => ¬ T x) = {y} := by
        rw [e]; ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · contradiction
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, a2⟩
      have r1 : r = 1 := by rw [hr, f, card_singleton]
      have q1 : q = 1 := by omega
      rw [f, sum_singleton]
      rw [ite_eq_left a1, add_zero] at R2
      rw [q1] at dle ⊢
      rw [r1]; push_cast at dle ⊢; linarith
    · have f : (hit G I v).filter (fun x => ¬ T x) = {u} := by
        rw [e]; ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · contradiction
        · rintro rfl; exact ⟨Or.inl rfl, a1⟩
      have r1 : r = 1 := by rw [hr, f, card_singleton]
      have q1 : q = 1 := by omega
      rw [f, sum_singleton]
      rw [ite_eq_left a2, add_zero] at R1
      rw [q1] at dle ⊢
      rw [r1]; push_cast at dle ⊢; linarith
    · have f : (hit G I v).filter (fun x => ¬ T x) = {u, y} := by
        rw [e]; ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, a1⟩
          · exact ⟨Or.inr rfl, a2⟩
      have r2 : r = 2 := by rw [hr, f, card_pair huy]
      have q0 : q = 0 := by omega
      rw [f, sum_pair huy]
      rw [ite_eq_right a2, cr y, ite_eq_right a2, ← hA] at R1
      rw [ite_eq_right a1, cr u, ite_eq_right a1, ← hA] at R2
      rw [q0] at dle ⊢
      rw [r2]; push_cast at dle ⊢; linarith
  · have wv : wt2 T U W I v = W h := ite_eq_right hv
    rw [wv, recv, ite_eq_right fun h => hv h.1, add_zero]
    by_cases h3 : 1 ≤ r ∨ 3 ≤ q
    · exact dle.trans (m2 h3)
    · have r0 : r = 0 := by omega
      have q2 : q = 2 := by omega
      have nb' : ¬ Big T G I v := fun hb => hb.2 ⟨hv, by omega, fun x hx => by
        by_contra hx'
        have : 0 < r := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hx'⟩⟩
        omega⟩
      rw [dq, ite_eq_right nb', q2, r0]; push_cast; linarith

/-- The two-class theorem at rank `k ≥ 3`. -/
theorem two_core (nB : ((univ.filter fun v => cd G v = B).card : ℝ) = p.b * p.n) :
    p.D * indCount G p.k ≤ (p.k + 1) * (indCount G (p.k + 1) : ℝ) := by
  obtain ⟨U, W, w⟩ := p.exists_weights
  set T := Tb G B with hT
  have cr := cd_real (G := G) p hB hAB hcd
  rw [← hT] at cr
  have k0 : 0 < p.k := by omega
  set γ : Finset V → ℝ := fun J => cst U W (hc T J) / p.d with hγ
  have base (I : Finset V) (hI : I ∈ ind G p.k) :
      p.D ≤ ∑ v, wt2 T U W I v - ∑ x ∈ I, (cd G x : ℝ) * wt2 T U W I x := by
    have o := w.out (hc T I) (hc_le T hI)
    have n1 : ((univ.filter fun v => T v).card : ℝ) = p.b * p.n := by
      rw [← nB]; congr 2; ext v; simp [hT, Tb]
    have n2 : ((univ.filter fun v => ¬ T v).card : ℝ) = p.a * p.m := by
      have := card_filter_add_card_filter_not (s := (univ : Finset V)) T
      rw [card_univ] at this
      have : ((univ.filter fun v => T v).card : ℝ) + (univ.filter fun v => ¬ T v).card =
        Fintype.card V := by exact_mod_cast this
      linarith
    have n3 : ((I.filter fun v => ¬ T v).card : ℝ) = p.k - hc T I := by
      have := card_filter_add_card_filter_not (s := I) T
      rw [(mem_ind.1 hI).2] at this
      have : ((I.filter fun v => T v).card : ℝ) + (I.filter fun v => ¬ T v).card = p.k := by
        exact_mod_cast this
      unfold hc; linarith
    have e1 : ∑ v, wt2 T U W I v = p.b * p.n * U (hc T I) + p.a * p.m * W (hc T I) := by
      rw [← sum_filter_add_sum_filter_not univ T, ← n1, ← n2, ← nsmul_eq_mul, ← nsmul_eq_mul,
        ← sum_const, ← sum_const]
      congr 1 <;> refine sum_congr rfl fun x hx => ?_
      · rw [wt2, ite_eq_left (mem_filter.1 hx).2]
      · rw [wt2, ite_eq_right (mem_filter.1 hx).2]
    have e2 : ∑ x ∈ I, (cd G x : ℝ) * wt2 T U W I x =
        hc T I * (p.b * U (hc T I)) + (p.k - hc T I) * (p.a * W (hc T I)) := by
      rw [← sum_filter_add_sum_filter_not I T, ← n3]
      conv_rhs => rw [← nsmul_eq_mul, ← nsmul_eq_mul]
      rw [show hc T I = (I.filter T).card from rfl, ← sum_const, ← sum_const]
      congr 1 <;> refine sum_congr rfl fun x hx => ?_
      · rw [cr, wt2, ite_eq_left (mem_filter.1 hx).2, ite_eq_left (mem_filter.1 hx).2]; rfl
      · rw [cr, wt2, ite_eq_right (mem_filter.1 hx).2, ite_eq_right (mem_filter.1 hx).2, hA]; rfl
    rw [e1, e2]
    linarith
  have pay := pairs_pay (G := G) T (k := p.k) (by omega) γ p.s0
    (fun J => div_nonneg (cst_nonneg _ _ _) p.d_pos.le) Par.s0_nonneg
    (fun I hI => by
      have := div_le_div_of_nonneg_right (w.cst_le (hc_le T hI)) p.d_pos.le
      rwa [mul_div_assoc] at this) p.d
    (fun x u hx hu => by
      have h1 : (nb G x).card - (nb G u).card ≤ (nb G x \ nb G u).card := le_card_sdiff _ _
      have h2 : (nb G x).card = B := hx
      have h3 : (nb G u).card = A := (hcd u).resolve_right hu
      have h4 : p.d = ((B - A : ℕ) : ℝ) := by
        rw [Nat.cast_sub hAB.le, ← hA, ← hB, p.hb, Par.d]; ring
      rw [h4]
      exact_mod_cast (by omega : B - A ≤ (nb G x \ nb G u).card))
  have loc := sum_le_sum fun I (hI : I ∈ ind G p.k) => sum_le_sum fun v (_ : v ∈ univ) =>
    local_budget p hk hA hB hAB hcd vol w hI v
  have ud := up_down (G := G) T p.k fun h => W h - U h
  have down : ∑ I ∈ ind G p.k, ∑ x, ∑ u,
      ((if Down (G := G) T I x u then W (hc T I) - U (hc T I) else 0) -
        if Down (G := G) T I x u then W (hc T I - 1) - U (hc T I - 1) else 0) ≤
      ∑ I ∈ ind G p.k, ∑ x, ∑ u, if Down (G := G) T I x u then p.d * γ I else 0 := by
    refine sum_le_sum fun I _ => sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
    split_ifs
    · rw [hγ, mul_div_cancel₀ _ p.d_pos.ne']; exact le_max_right _ _
    · simp
  simp only [sum_sub_distrib] at down
  have ext := extension (G := G) T U W p.k w.inc
  have bal := sum_le_sum base
  rw [sum_const, nsmul_eq_mul] at bal
  have split := sum_congr (rfl : ind G p.k = ind G p.k) fun I _ =>
    (balance_sum (G := G) (wt2 T U W I) I).trans (by rw [excess_split])
  simp only [sum_add_distrib, sum_sub_distrib] at split bal
  rw [split] at ext
  unfold indCount at ext ⊢
  linarith

end TwoClass

/-! ### The polynomial statement -/

theorem lin_mul_coeff (a b : ℝ) (m n j : ℕ) :
    (lin b ^ n * lin a ^ m).coeff j = TwoClass.Bc a b m n j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun h _ => ?_
  rw [lin_pow_coeff, lin_pow_coeff]; rfl

theorem Bc_zero (a b : ℝ) {m n j : ℕ} (h : m + n < j) : TwoClass.Bc a b m n j = 0 := by
  refine sum_eq_zero fun i _ => ?_
  unfold TwoClass.W
  by_cases h1 : n < i
  · rw [Nat.choose_eq_zero_of_lt h1]; simp
  · rw [Nat.choose_eq_zero_of_lt (show m < j - i by omega)]; simp

/-- One closed degree. -/
theorem one_degree {A : ℕ} (hA : 0 < A) {N : ℕ} (hN : Fintype.card V = A * N)
    (h : ∀ v, cd G v = A) (k : ℕ) :
    (indCount G k : ℝ) * (N.choose (k + 1) * (A : ℝ) ^ (k + 1)) ≤
      indCount G (k + 1) * (N.choose k * (A : ℝ) ^ k) := by
  have ext := TwoClass.extension (G := G) (fun _ => False) (fun _ => 1) (fun _ => 1) k
    (fun h _ => by linarith)
  have low : ∀ I ∈ ind G k, (A : ℝ) * (N - k) ≤
      ∑ v with TwoClass.hit G I v = ∅,
        TwoClass.wt2 (fun _ => False) (fun _ => 1) (fun _ => 1) I v := by
    intro I hI
    have w1 : TwoClass.wt2 (fun _ => False) (fun _ => (1 : ℝ)) (fun _ => 1) I = fun _ : V => 1 := by
      ext v; simp [TwoClass.wt2]
    rw [w1, TwoClass.balance_sum]
    have e : 0 ≤ ∑ v, TwoClass.exv (G := G) (fun _ => (1 : ℝ)) I v := by
      refine sum_nonneg fun v _ => ?_
      unfold TwoClass.exv
      split_ifs with h0
      · exact le_rfl
      · have : 0 < (TwoClass.hit G I v).card := card_pos.2 (nonempty_iff_ne_empty.2 h0)
        have : (1 : ℝ) ≤ (TwoClass.hit G I v).card := by exact_mod_cast this
        simp only [sum_const, nsmul_eq_mul, mul_one]; linarith
    simp only [h, sum_const, nsmul_eq_mul, mul_one, card_univ, hN, (mem_ind.1 hI).2] at e ⊢
    push_cast
    linarith
  have s := (sum_le_sum low).trans ext
  rw [sum_const, nsmul_eq_mul] at s
  have c := TwoClass.choose_step N k
  have k1 : (0 : ℝ) < k + 1 := by positivity
  have t : (0 : ℝ) ≤ N.choose k * (A : ℝ) ^ k := by positivity
  refine le_of_mul_le_mul_left ?_ k1
  calc ((k : ℝ) + 1) * (indCount G k * (N.choose (k + 1) * (A : ℝ) ^ (k + 1)))
      = (ind G k).card * ((A : ℝ) * (N - k)) * (N.choose k * (A : ℝ) ^ k) := by
        rw [pow_succ, indCount]; linear_combination ((ind G k).card * (A : ℝ) ^ k * A) * c
    _ ≤ (k + 1) * (indCount G (k + 1) : ℝ) * (N.choose k * (A : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right s t
    _ = _ := by ring

/-- The benchmark of a graph with closed degrees `A ≠ B`. -/
theorem benchR_two {A B : ℕ} (hne : A ≠ B) (h : ∀ v, cd G v = A ∨ cd G v = B)
    (hA : ∃ v, cd G v = A) (hB : ∃ v, cd G v = B) :
    benchR (Fintype.card V + 1) (degCount G) =
      lin (B : ℝ) ^ (degCount G B / B) * lin (A : ℝ) ^ (degCount G A / A) := by
  have le (i : ℕ) (hi : ∃ v, cd G v = i) : i ∈ range (Fintype.card V + 1) := by
    obtain ⟨v, rfl⟩ := hi
    exact mem_range.2 (Nat.lt_succ_of_le (card_le_univ _))
  rw [benchR, ← prod_subset (s₁ := {B, A}) (by
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact le _ hB
    · rw [mem_singleton.1 hi]; exact le _ hA) (fun i _ hi => ?_), prod_pair hne.symm]
  have : degCount G i = 0 := by
    rw [degCount_eq]
    refine card_eq_zero.2 (filter_false_of_mem fun v _ e => hi ?_)
    rcases h v with h | h <;> simp [← e, h]
  rw [this, Nat.zero_div, pow_zero]

theorem benchR_one {A : ℕ} (h : ∀ v, cd G v = A) (hA : ∃ v, cd G v = A) :
    benchR (Fintype.card V + 1) (degCount G) = lin (A : ℝ) ^ (degCount G A / A) := by
  obtain ⟨v, hv⟩ := hA
  rw [benchR, prod_eq_single_of_mem A (mem_range.2 (Nat.lt_succ_of_le (hv ▸ card_le_univ _)))]
  intro i _ hi
  have : degCount G i = 0 := by
    rw [degCount_eq]
    exact card_eq_zero.2 (filter_false_of_mem fun v _ e => hi (e.symm.trans (h v)))
  rw [this, Nat.zero_div, pow_zero]

/-- The comparison for at most two closed degrees. -/
theorem two_cmp (hG : Divisible G) {A B : ℕ} (hAB : A ≤ B) (hBA : B ≤ 2 * A)
    (h' : ∀ v, cd G v = A ∨ cd G v = B) (k : ℕ) :
    (indCount G k : ℝ) * (benchR (Fintype.card V + 1) (degCount G)).coeff (k + 1) ≤
      indCount G (k + 1) * (benchR (Fintype.card V + 1) (degCount G)).coeff k := by
  -- one class
  have one (E : ℕ) (hE : ∀ v, cd G v = E) (ex : ∃ v, cd G v = E) :
      (indCount G k : ℝ) * (benchR (Fintype.card V + 1) (degCount G)).coeff (k + 1) ≤
      indCount G (k + 1) * (benchR (Fintype.card V + 1) (degCount G)).coeff k := by
    have pos : 0 < E := by obtain ⟨v, rfl⟩ := ex; exact cd_pos v
    have cE : degCount G E = Fintype.card V := by
      rw [degCount_eq, filter_true_of_mem fun v _ => hE v, card_univ]
    rw [benchR_one hE ex, lin_pow_coeff, lin_pow_coeff]
    exact one_degree pos (by rw [cE]; exact (Nat.mul_div_cancel' (cE ▸ hG E)).symm) hE k
  by_cases eA : ∃ v, cd G v = A
  swap
  · by_cases eB : ∃ v, cd G v = B
    · exact one B (fun v => (h' v).resolve_left fun e => eA ⟨v, e⟩) eB
    · have empty : IsEmpty V := ⟨fun v => (h' v).elim (fun e => eA ⟨v, e⟩) fun e => eB ⟨v, e⟩⟩
      obtain ⟨ι, _, s, hs, e⟩ := hG.matches
      rw [← e, genB_coeff, genB_coeff]
      exact hs.low_rank (D := 0) (fun v => empty.elim v) (by simp)
  by_cases eB : ∃ v, cd G v = B
  swap
  · exact one A (fun v => (h' v).resolve_right fun e => eB ⟨v, e⟩) eA
  rcases hAB.eq_or_lt with rfl | hlt
  · exact one A (fun v => (h' v).elim id id) eA
  -- small sizes
  by_cases k2 : k ≤ 2
  · obtain ⟨ι, _, s, hs, e⟩ := hG.matches
    rw [← e, genB_coeff, genB_coeff]
    exact hs.rank_two k2
  rw [benchR_two hlt.ne h' eA eB, lin_mul_coeff, lin_mul_coeff]
  set m := degCount G A / A with hm
  set n := degCount G B / B with hn
  have A0 : 0 < A := by obtain ⟨v, rfl⟩ := eA; exact cd_pos v
  have mA : A * m = degCount G A := Nat.mul_div_cancel' (hG A)
  have nB : B * n = degCount G B := Nat.mul_div_cancel' (hG B)
  have pos (E : ℕ) (ex : ∃ v, cd G v = E) : 0 < degCount G E := by
    obtain ⟨v, hv⟩ := ex
    rw [degCount_eq]; exact card_pos.2 ⟨v, by simp [hv]⟩
  have m0 : 0 < m := Nat.pos_of_mul_pos_left (mA ▸ pos A eA)
  have n0 : 0 < n := Nat.pos_of_mul_pos_left (nB ▸ pos B eB)
  by_cases kN : k < m + n
  swap
  · rw [Bc_zero _ _ (show m + n < k + 1 by omega), mul_zero]
    refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => ?_)
    unfold TwoClass.W; positivity
  have A0' : (0 : ℝ) < A := by exact_mod_cast A0
  have lt' : (A : ℝ) < B := by exact_mod_cast hlt
  have le' : (B : ℝ) ≤ 2 * A := by exact_mod_cast hBA
  let p : TwoClass.Par :=
    { a := A, b := B, x := (B - A) / A, m := m, n := n, k := k
      ha := A0'
      hx := div_pos (by linarith) A0'
      hx1 := by rw [div_le_one A0']; linarith
      hb := by field_simp; ring
      hm := m0, hn := n0, hk := by omega, hkN := kN }
  have cA : ((univ.filter fun v => cd G v = A).card : ℝ) = A * m := by
    rw [← degCount_eq, ← mA]; push_cast; ring
  have cB : ((univ.filter fun v => cd G v = B).card : ℝ) = B * n := by
    rw [← degCount_eq, ← nB]; push_cast; ring
  have vol : (Fintype.card V : ℝ) = A * m + B * n := by
    rw [← cA, ← cB, ← Nat.cast_add, ← card_univ]
    congr 1
    rw [← card_union_of_disjoint (disjoint_filter.2 fun v _ e1 e2 => hlt.ne (e1.symm.trans e2))]
    congr 1
    ext v; simpa using h' v
  have core := TwoClass.two_core (G := G) p (by change 3 ≤ k; omega) (A := A) (B := B) rfl rfl hlt
    h' vol cB
  have Bp : 0 < TwoClass.Bc (A : ℝ) B m n k := TwoClass.Par.Bc_pos (p := p)
  have eD : p.D = (k + 1) * TwoClass.Bc (A : ℝ) B m n (k + 1) / TwoClass.Bc (A : ℝ) B m n k := rfl
  rw [eD, div_mul_eq_mul_div, div_le_iff₀ Bp] at core
  change ((k : ℝ) + 1) * TwoClass.Bc (A : ℝ) B m n (k + 1) * indCount G k ≤
    ((k : ℝ) + 1) * indCount G (k + 1) * TwoClass.Bc (A : ℝ) B m n k at core
  have k1 : (0 : ℝ) < k + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ k1
  linarith

/-- **Two degrees.** Let `G` be divisible, and let every vertex in a component that is not complete
have closed degree `A` or `B`, where `A ≤ B ≤ 2 A`. Then the comparison holds for every size `k`.
There is no condition on the order of `G`. -/
theorem two_degrees (hG : Divisible G) {A B : ℕ} (hAB : A ≤ B) (hBA : B ≤ 2 * A)
    (h : ∀ v, ¬ G.IsClique (G.connectedComponentMk v).supp →
      G.degree v + 1 = A ∨ G.degree v + 1 = B) (k : ℕ) :
    numIndep G k * (benchmark G).coeff (k + 1) ≤ numIndep G (k + 1) * (benchmark G).coeff k := by
  obtain ⟨W, iW, H, L, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hG.split
  refine Good.final ?_ k
  have hH : ∀ w, cd H w = A ∨ cd H w = B := fun w => by
    obtain ⟨v, hv, e⟩ := h4 w
    rw [← e, cd_degree]
    exact h v ((onPath_iff v).1 hv)
  rw [h7, h8]
  obtain ⟨ι, _, s, hs, e⟩ := h2.matches
  refine Good.multiset ⟨fun k => ?_, genA_nn, e ▸ genB_nn s, e ▸ hs.genB_init⟩ L
  rw [genA_coeff, genA_coeff]
  exact two_cmp h2 hAB hBA hH k

end FixedSize
