import Conjectures.DaviesKangOccupancy.Basic

open Finset DaviesKangOccupancy
open scoped Classical

/-!
# Sums over independent sets of a fixed size

Weighted counts, available vertices, the insertion of a vertex, exchanges of a selected vertex with
a vertex whose only hit it is, and the growth of the total overlap.
-/

noncomputable section
namespace FixedSize.FreeVolume
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → ℝ)

/-- The total weight of the independent `k`-sets. -/
def coeff (k : ℕ) := S G x (fun I => I.card = k) (fun _ => 1)

/-- Vertices that can be added to `I`. -/
def avail (I : Finset V) := univ.filter (fun v => Disjoint I (nb G v))

/-- Their total weight. -/
def free (I : Finset V) := ∑ v ∈ avail G I, x v

@[simp] theorem coeff_zero : coeff G x 0 = 1 := by
  rw [coeff, S_def, sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [indep_empty, wt]
  · intro I _ h; simp [h]

theorem rank_const (k : ℕ) (c : ℝ) :
    S G x (fun I => I.card = k) (fun _ => c) = c * coeff G x k := by
  rw [coeff, ← S_const_mul]; simp

/-- Mark a selected vertex, or insert it into a smaller set. -/
theorem mark (k : ℕ) (f : V → Finset V → ℝ) :
    S G x (fun I => I.card = k+1) (fun I => ∑ v ∈ I, f v I) =
    S G x (fun I => I.card = k) (fun I => ∑ v ∈ avail G I, x v * f v (insert v I)) := by
  have aux (I : Finset V) : ∑ v ∈ I, f v I = ∑ v, if v ∈ I then f v I else 0 := by
    rw [← sum_filter]; simp
  simp_rw [aux, avail, sum_filter]
  rw [S_sum, S_sum]
  apply sum_congr rfl
  intro v _
  have cut (P Q : Finset V → Prop) [DecidablePred Q] (g : Finset V → ℝ) :
      S G x P (fun I => if Q I then g I else 0) = S G x (fun I => P I ∧ Q I) g := by
    rw [S_def, S_def]
    apply sum_congr rfl
    intro I _
    by_cases q : Q I <;> simp [q]
  rw [cut _ (fun I => v ∈ I) (f v), S_insert,
    cut _ (fun I => Disjoint I (nb G v)) (fun I => x v * f v (insert v I)), S_const_mul]
  congr 1
  apply S_congr _ (fun _ _ _ => rfl)
  intro I _
  by_cases h : Disjoint I (nb G v)
  · have hn : v ∉ I := fun hv => disjoint_left.mp h hv (self_mem_nb G v)
    simp [h, card_insert_of_notMem hn]
  · simp [h]

theorem extensions (k : ℕ) :
    S G x (fun I => I.card = k) (free G x) = (k+1 : ℝ) * coeff G x (k+1) := by
  have h := mark G x k (fun _ _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  unfold free
  rw [← h, ← rank_const]
  apply S_congr (fun _ _ => Iff.rfl)
  intro I _ hI
  simp [hI]

def hits (I : Finset V) (u : V) := I ∩ nb G u
def overlap (I : Finset V) := ∑ u, x u * ((hits G I u).card - 1 : ℕ)
def excess (k : ℕ) := S G x (fun I => I.card = k) (overlap G x)

theorem load (I : Finset V) :
    ∑ a ∈ I, sN G x a = ∑ u, x u * (hits G I u).card := by
  simp only [sN, nb, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  have e : hits G I u = I.filter (fun a => u = a ∨ G.Adj a u) := by
    ext a
    simp only [hits, mem_inter, mem_filter, ← mem_nb, mem_nb_comm (v := u) (u := a)]
  rw [e, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem balance (I : Finset V) :
    free G x I + ∑ a ∈ I, sN G x a = (∑ u, x u) + overlap G x I := by
  rw [free, avail, sum_filter, load, overlap, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h : Disjoint I (nb G u)
  · simp [h, hits, disjoint_iff_inter_eq_empty.mp h]
  · have hp : 1 ≤ (hits G I u).card := card_pos.mpr
      (ne_empty_iff_nonempty.mp (mt disjoint_iff_inter_eq_empty.mpr h))
    rw [ite_eq_right h, Nat.cast_sub hp, Nat.cast_one]
    ring

theorem excess_nonneg (hx : ∀ v, 0 ≤ x v) (k : ℕ) : 0 ≤ excess G x k :=
  S_nonneg hx fun _ _ _ => sum_nonneg fun u _ => mul_nonneg (hx u) (Nat.cast_nonneg _)

variable {U : Type*} [Fintype U] (H : SimpleGraph U) (y : U → ℝ)

theorem overlap_nonneg (hx : ∀ v, 0 ≤ x v) (I : Finset V) : 0 ≤ overlap G x I :=
  sum_nonneg fun u _ => mul_nonneg (hx u) (Nat.cast_nonneg _)

theorem overlap_pos (hx : ∀ v, 0 < x v) (I : Finset V) (u : V)
    (hu : 1 < (hits G I u).card) : 0 < overlap G x I := by
  apply sum_pos' (fun a _ => mul_nonneg (hx a).le (Nat.cast_nonneg _))
  exact ⟨u, mem_univ _, mul_pos (hx u) (Nat.cast_pos.mpr (by omega))⟩

theorem excess_pos_of (hx : ∀ v, 0 < x v) (k : ℕ) (I : Finset V) (hi : Indep G I)
    (hk : I.card = k) (u : V) (hu : 1 < (hits G I u).card) : 0 < excess G x k := by
  unfold excess S
  apply sum_pos' (fun J _ => mul_nonneg (wt_pos hx J).le (overlap_nonneg G x (fun a => (hx a).le) J))
  exact ⟨I, by simp only [mem_filter, mem_univ, hi, hk, and_self], mul_pos (wt_pos hx I) (overlap_pos G x hx I u hu)⟩

theorem path_pair (hn : ¬ Cluster G) :
    ∃ I : Finset V, Indep G I ∧ I.card = 2 ∧ ∃ u, 1 < (hits G I u).card := by
  unfold Cluster at hn
  push Not at hn
  obtain ⟨a,u,b,ha,hb,hab,hnab⟩ := hn
  refine ⟨{a,b}, ?_, by simp [hab], u, ?_⟩
  · have hba : ¬ G.Adj b a := fun e => hnab e.symm
    simp [Indep, hnab, hba]
  · have e : hits G {a,b} u = {a,b} := inter_eq_left.mpr (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_nb.mpr (.inr ha.symm)
      · exact mem_nb.mpr (.inr hb))
    simp [e, hab]

/-- The deletion form of marking, useful even when the statistic is nonlinear. -/
theorem deletion (k : ℕ) (g : Finset V → ℝ) :
    S G x (fun I => I.card = k+1) (fun I => ∑ a ∈ I, g (I.erase a)) =
    S G x (fun I => I.card = k) (fun I => free G x I * g I) := by
  rw [mark G x k (fun a I => g (I.erase a))]
  apply S_congr (fun _ _ => Iff.rfl)
  intro I _ _
  rw [free, sum_mul]
  apply sum_congr rfl
  intro a ha
  have hn : a ∉ I := fun h =>
    disjoint_left.mp (mem_filter.mp ha).2 h (self_mem_nb G a)
  rw [erase_insert hn]

def multi (I : Finset V) := ∑ u, if 2 ≤ (hits G I u).card then x u else 0

theorem hit_erase (I : Finset V) (u a : V) :
    hits G (I.erase a) u = (hits G I u).erase a := by
  ext b
  simp [hits]

theorem local_delete (I : Finset V) (u : V) (k : ℕ) (hk : I.card = k+1) :
    (∑ a ∈ I, ((↑((hits G (I.erase a) u).card - 1 : ℕ)) : ℝ)) +
      (if 2 ≤ (hits G I u).card then (1 : ℝ) else 0) =
    k * (↑((hits G I u).card - 1 : ℕ) : ℝ) := by
  let T := hits G I u
  by_cases h : 2 ≤ T.card
  · have aux (a : V) : (↑((hits G (I.erase a) u).card - 1 : ℕ) : ℝ) =
        (↑(T.card - 1 : ℕ) : ℝ) - if a ∈ T then 1 else 0 := by
      rw [hit_erase]
      change (↑((T.erase a).card - 1 : ℕ) : ℝ) = _
      by_cases ha : a ∈ T
      · rw [card_erase_of_mem ha, ite_eq_left ha, Nat.cast_sub (by omega : 1 ≤ T.card - 1), Nat.cast_one]
      · simp [ha]
    have ef : I.filter (fun a => a ∈ T) = T := by
      ext a
      simp [T, hits]
    simp_rw [aux]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole, ef, hk, ite_eq_left h]
    change _ = _ * (↑(T.card - 1 : ℕ) : ℝ)
    rw [Nat.cast_sub (by omega : 1 ≤ T.card), Nat.cast_add, Nat.cast_one]
    ring
  · have hz (a : V) : (hits G (I.erase a) u).card - 1 = 0 := by
      rw [hit_erase]
      exact Nat.sub_eq_zero_of_le ((card_le_card (erase_subset _ _)).trans (by change T.card ≤ 1; omega))
    have ht : (hits G I u).card - 1 = 0 := by change T.card - 1 = 0; omega
    simp [hz, ht, show ¬ 2 ≤ (hits G I u).card from h]

theorem overlap_delete (I : Finset V) (k : ℕ) (hk : I.card = k+1) :
    (∑ a ∈ I, overlap G x (I.erase a)) + multi G x I = k * overlap G x I := by
  unfold overlap multi
  rw [sum_comm, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← mul_sum, mul_left_comm (k : ℝ)]
  have e := congrArg (fun z : ℝ => x u * z) (local_delete G I u k hk)
  simpa only [mul_add, mul_ite, mul_one, mul_zero] using e

theorem growth_identity (k : ℕ) :
    S G x (fun I => I.card = k) (fun I => free G x I * overlap G x I) +
      S G x (fun I => I.card = k+1) (multi G x) = k * excess G x (k+1) := by
  rw [← deletion, ← S_add, excess, ← S_const_mul]
  exact S_congr (fun _ _ => Iff.rfl) (fun I _ hk => overlap_delete G x I k hk)

theorem growth (hx : ∀ v, 0 ≤ x v) (D : ℝ) (hd : ∀ v, sN G x v ≤ D) (k : ℕ) :
    ((∑ v, x v) - k * D) * excess G x k +
      S G x (fun I => I.card = k+1) (multi G x) ≤ k * excess G x (k+1) := by
  rw [← growth_identity, excess, ← S_const_mul]
  apply add_le_add_left
  apply S_mono hx
  intro I _ hi
  apply mul_le_mul_of_nonneg_right _ (overlap_nonneg G x hx I)
  have hl : ∑ a ∈ I, sN G x a ≤ k * D := by
    simpa [hi] using sum_le_sum (s := I) (fun a _ => hd a)
  linarith [balance G x I, overlap_nonneg G x hx I]

/-- The selected blocker a can trade with u exactly when it is the only hit.
Including a = u adds zero and avoids special cases. -/
def trade (f : V → ℝ) (I : Finset V) (a : V) :=
  ∑ u ∈ nb G a, if Disjoint (I.erase a) (nb G u) then x u * (f a - f u) else 0

def kernel (f : V → ℝ) (a u : V) : ℝ :=
  if u ∈ nb G a then x a * (x u * (f a - f u)) else 0

theorem kernel_zero (f : V → ℝ) (T : Finset V) : ∑ a ∈ T, ∑ u ∈ T, kernel G x f a u = 0 := by
  have h : ∑ a ∈ T, ∑ u ∈ T, kernel G x f a u = -(∑ a ∈ T, ∑ u ∈ T, kernel G x f a u) := by
    conv_rhs => rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    unfold kernel
    simp only [mem_nb_comm (v := a) (u := u)]
    split_ifs <;> ring
  linarith

theorem trade_zero (f : V → ℝ) (k : ℕ) :
    S G x (fun I => I.card = k+1) (fun I => ∑ a ∈ I, trade G x f I a) = 0 := by
  rw [mark G x k (fun a I => trade G x f I a), S]
  apply sum_eq_zero
  intro I _
  suffices h : (∑ a ∈ avail G I, x a * trade G x f (insert a I) a) = 0 by rw [h, mul_zero]
  rw [← kernel_zero G x f (avail G I)]
  apply sum_congr rfl
  intro a ha
  have hn : a ∉ I := fun h =>
    disjoint_left.mp (mem_filter.mp ha).2 h (self_mem_nb G a)
  rw [trade, erase_insert hn, mul_sum, avail, sum_filter]
  have e : nb G a = univ.filter (fun u => u ∈ nb G a) := by simp
  conv_lhs => rw [e, sum_filter]
  apply sum_congr rfl
  intro u _
  unfold kernel
  split_ifs <;> simp

/-- Signed overlap at a center. -/
def signed (f : V → ℝ) (I : Finset V) := ∑ u, x u *
  (if 2 ≤ (hits G I u).card then (∑ a ∈ hits G I u, f a) - f u else 0)

def privateAt (f : V → ℝ) (I : Finset V) (u : V) :=
  ∑ a ∈ hits G I u, if Disjoint (I.erase a) (nb G u) then x u * (f a - f u) else 0

theorem trade_sum (f : V → ℝ) (I : Finset V) :
    ∑ a ∈ I, trade G x f I a = ∑ u, privateAt G x f I u := by
  have e (a : V) : nb G a = univ.filter (fun u => a ∈ nb G u) := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_nb_comm (v := a) (u := u)]
  unfold trade
  conv_lhs => enter [2, a]; rw [e a, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  have et : hits G I u = I.filter (fun a => a ∈ nb G u) := by ext; simp [hits]
  rw [privateAt, et, sum_filter]

theorem split_center (f : V → ℝ) (I : Finset V) (u : V) :
    (if Disjoint I (nb G u) then x u * f u else 0) +
      (∑ a ∈ hits G I u, x u * f a) - x u * f u =
    x u * (if 2 ≤ (hits G I u).card then (∑ a ∈ hits G I u, f a) - f u else 0) +
      privateAt G x f I u := by
  have ea (a : V) (ha : a ∈ hits G I u) :
      Disjoint (I.erase a) (nb G u) ↔ (hits G I u).card ≤ 1 := by
    rw [disjoint_iff_inter_eq_empty]
    change hits G (I.erase a) u = ∅ ↔ _
    rw [hit_erase, ← card_eq_zero, card_erase_of_mem ha, Nat.sub_eq_zero_iff_le]
  by_cases hd : Disjoint I (nb G u)
  · have e : hits G I u = ∅ := disjoint_iff_inter_eq_empty.mp hd
    simp [privateAt, e, hd]
  have hp : 0 < (hits G I u).card := card_pos.mpr
    (ne_empty_iff_nonempty.mp (mt disjoint_iff_inter_eq_empty.mpr hd))
  rw [ite_eq_right hd, zero_add, ← mul_sum]
  by_cases h : 2 ≤ (hits G I u).card
  · have hz : privateAt G x f I u = 0 := by
      apply sum_eq_zero
      intro a ha
      rw [ite_eq_right (mt (ea a ha).mp (by omega))]
    simp [h, hz, mul_sub]
  · have he : privateAt G x f I u = ∑ a ∈ hits G I u, x u * (f a - f u) := by
      apply sum_congr rfl
      intro a ha
      simp [(ea a ha).mpr (by omega)]
    rw [he, ← mul_sum, sum_sub_distrib, sum_const, show (hits G I u).card = 1 by omega]
    simp [mul_sub]

theorem signed_balance (f : V → ℝ) (I : Finset V) :
    (∑ u ∈ avail G I, x u * f u) + (∑ a ∈ I, sN G x a * f a) - (∑ u, x u * f u) =
    signed G x f I + ∑ a ∈ I, trade G x f I a := by
  have e : ∑ a ∈ I, sN G x a * f a = ∑ u, ∑ a ∈ hits G I u, x u * f a := by
    have en (a : V) : nb G a = univ.filter (fun u => a ∈ nb G u) := by
      ext u; simp only [mem_filter, mem_univ, true_and, mem_nb_comm (v := a) (u := u)]
    unfold sN
    conv_lhs => enter [2, a]; rw [sum_mul, en a, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    have et : hits G I u = I.filter (fun a => a ∈ nb G u) := by ext; simp [hits]
    rw [et, sum_filter]
  rw [e, trade_sum, avail, sum_filter, signed, ← sum_add_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl (fun u _ => split_center G x f I u)

theorem signed_insertion (f : V → ℝ) (k : ℕ) :
    S G x (fun I => I.card = k+1) (fun I => ∑ u ∈ avail G I, x u * f u) +
    S G x (fun I => I.card = k) (fun I => ∑ a ∈ avail G I, x a * (sN G x a * f a)) -
    (∑ u, x u * f u) * coeff G x (k+1) =
    S G x (fun I => I.card = k+1) (signed G x f) := by
  rw [← mark G x k (fun a _ => sN G x a * f a), ← rank_const, ← S_add, ← S_sub]
  conv_rhs => rw [← add_zero (S _ _ _ _), ← trade_zero G x f k, ← S_add]
  exact S_congr (fun _ _ => Iff.rfl) (fun I _ _ => signed_balance G x f I)

def avoiding (k : ℕ) (u : V) := S G x (fun I => I.card = k ∧ Disjoint I (nb G u)) (fun _ => 1)

theorem test_free (k : ℕ) (g : V → ℝ) :
    S G x (fun I => I.card = k) (fun I => ∑ u ∈ avail G I, g u) =
    ∑ u, g u * avoiding G x k u := by
  simp_rw [avail, sum_filter]
  rw [S_sum]
  apply sum_congr rfl
  intro u _
  rw [avoiding, ← S_const_mul, S_def, S_def]
  apply sum_congr rfl
  intro I _
  by_cases h : Disjoint I (nb G u) <;> simp [h]

theorem discrepancy (k : ℕ) (f : V → ℝ) :
    (∑ u, x u * f u * (avoiding G x (k+1) u + sN G x u * avoiding G x k u - coeff G x (k+1))) =
    S G x (fun I => I.card = k+1) (signed G x f) := by
  rw [← signed_insertion, test_free, test_free, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  ring

end FixedSize.FreeVolume

