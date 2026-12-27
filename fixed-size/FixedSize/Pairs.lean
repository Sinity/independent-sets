import FixedSize.Costs
import FixedSize.LowRank

/-!
# Exchanges with two classes of vertices

`T` is the class of vertices of larger closed degree. An available vertex `v` of the independent set
`I` has weight `U h` if `T v` and `W h` otherwise, where `h` is the number of vertices of `I` in `T`.
-/

open Finset DaviesKangOccupancy
open scoped Classical

noncomputable section

namespace FixedSize.TwoClass

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The selected vertices in the closed neighbourhood of `v`. -/
def hit (G : SimpleGraph V) (I : Finset V) (v : V) : Finset V := I ∩ nb G v

theorem mem_hit {I : Finset V} {v x : V} : x ∈ hit G I v ↔ x ∈ I ∧ x ∈ nb G v := mem_inter

theorem hit_unique {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {x y : V} (hx : x ∈ I) (hy : y ∈ I)
    (h : x ∈ nb G y) : x = y := by
  rcases mem_nb.1 h with h | h
  · exact h
  · exact absurd h ((mem_ind.1 hI).1 y hy x hx)

theorem hit_self {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) {x : V} (hx : x ∈ I) :
    hit G I x = {x} := by
  ext y
  rw [mem_hit, mem_singleton]
  exact ⟨fun h => hit_unique hI h.1 hx h.2, fun h => by rw [h]; exact ⟨hx, self_mem_nb G x⟩⟩

/-- Adding a vertex without hits. -/
theorem insert_ind {k : ℕ} {I : Finset V} {v : V} (hI : I ∈ ind G k) (hv : hit G I v = ∅) :
    insert v I ∈ ind G (k + 1) ∧ v ∉ I := by
  have h0 (x : V) (hx : x ∈ I) : x ∉ nb G v := fun h => by
    have : x ∈ hit G I v := mem_hit.2 ⟨hx, h⟩
    rw [hv] at this; exact absurd this (notMem_empty x)
  have hvI : v ∉ I := fun h => h0 v h (self_mem_nb G v)
  obtain ⟨a, b⟩ := mem_ind.1 hI
  refine ⟨mem_ind.2 ⟨fun x hx y hy hxy => ?_, by rw [card_insert_of_notMem hvI, b]⟩, hvI⟩
  rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
  · exact G.irrefl hxy
  · exact h0 y hy' (mem_nb.2 (Or.inr hxy))
  · exact h0 x hx' (mem_nb.2 (Or.inr hxy.symm))
  · exact a x hx' y hy' hxy

theorem erase_ind {k : ℕ} {I : Finset V} {v : V} (hI : I ∈ ind G (k + 1)) (hv : v ∈ I) :
    I.erase v ∈ ind G k ∧ hit G (I.erase v) v = ∅ := by
  obtain ⟨a, b⟩ := mem_ind.1 hI
  refine ⟨mem_ind.2 ⟨fun x hx y hy => a x (mem_of_mem_erase hx) y (mem_of_mem_erase hy), by
    rw [card_erase_of_mem hv, b]; rfl⟩, ?_⟩
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_hit.1 hx
  exact ne_of_mem_erase h1 (hit_unique hI (mem_of_mem_erase h1) hv h2)

variable (T : V → Prop) (U W : ℕ → ℝ)

/-- The number of selected vertices in `T`. -/
def hc (I : Finset V) : ℕ := (I.filter T).card

/-- The weight of a vertex at `I`. -/
def wt2 (I : Finset V) (v : V) : ℝ := if T v then U (hc T I) else W (hc T I)

theorem hc_le {k : ℕ} {I : Finset V} (hI : I ∈ ind G k) : hc T I ≤ k :=
  (mem_ind.1 hI).2 ▸ card_filter_le _ _

/-- Every independent `(k+1)`-set receives at most `k + 1`. -/
theorem extension (k : ℕ)
    (hinc : ∀ h ≤ k + 1, (h : ℝ) * U (h - 1) + ((k : ℝ) + 1 - h) * W h ≤ k + 1) :
    ∑ I ∈ ind G k, ∑ v with hit G I v = ∅, wt2 T U W I v ≤ (k + 1) * (indCount G (k + 1) : ℝ) := by
  have e : ∑ I ∈ ind G k, ∑ v with hit G I v = ∅, wt2 T U W I v =
      ∑ J ∈ ind G (k + 1), ∑ v ∈ J, wt2 T U W (J.erase v) v := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun q => ⟨insert q.2 q.1, q.2⟩) (fun q => ⟨q.1.erase q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨I, v⟩ hq
      obtain ⟨h1, h2⟩ := mem_sigma.1 hq
      exact mem_sigma.2 ⟨(insert_ind h1 (mem_filter.1 h2).2).1, mem_insert_self _ _⟩
    · rintro ⟨J, v⟩ hq
      obtain ⟨h1, h2⟩ := mem_sigma.1 hq
      have := erase_ind h1 h2
      exact mem_sigma.2 ⟨this.1, mem_filter.2 ⟨mem_univ _, this.2⟩⟩
    · rintro ⟨I, v⟩ hq
      obtain ⟨h1, h2⟩ := mem_sigma.1 hq
      simp only [erase_insert (insert_ind h1 (mem_filter.1 h2).2).2]
    · rintro ⟨J, v⟩ hq
      obtain ⟨h1, h2⟩ := mem_sigma.1 hq
      simp only [insert_erase h2]
    · rintro ⟨I, v⟩ hq
      obtain ⟨h1, h2⟩ := mem_sigma.1 hq
      simp only [erase_insert (insert_ind h1 (mem_filter.1 h2).2).2]
  rw [e]
  have b : ∀ J ∈ ind G (k + 1), ∑ v ∈ J, wt2 T U W (J.erase v) v ≤ (k : ℝ) + 1 := by
    intro J hJ
    have c := (mem_ind.1 hJ).2
    refine le_trans (le_of_eq ?_) (hinc (hc T J) (hc_le T hJ))
    rw [← sum_filter_add_sum_filter_not J T]
    have c1 : ∑ v ∈ J with T v, wt2 T U W (J.erase v) v = (hc T J : ℝ) * U (hc T J - 1) := by
      rw [hc, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun v hv => ?_
      rw [wt2, ite_eq_left (mem_filter.1 hv).2, hc, filter_erase, card_erase_of_mem hv]
    have c2 : ∑ v ∈ J with ¬ T v, wt2 T U W (J.erase v) v =
        ((J.filter fun v => ¬ T v).card : ℝ) * W (hc T J) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun v hv => ?_
      rw [wt2, ite_eq_right (mem_filter.1 hv).2, hc, filter_erase, erase_eq_of_notMem fun h =>
        (mem_filter.1 hv).2 (mem_filter.1 h).2]
      rfl
    have c3 : ((J.filter fun v => ¬ T v).card : ℝ) = k + 1 - hc T J := by
      have := card_filter_add_card_filter_not (s := J) T
      rw [c] at this
      unfold hc
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast this
    rw [c1, c2, c3]
  calc _ ≤ ∑ J ∈ ind G (k + 1), ((k : ℝ) + 1) := sum_le_sum b
    _ = _ := by rw [sum_const, nsmul_eq_mul, indCount]; ring

/-- The excess at `v`: the weight of the hits minus the weight of `v`, if `v` is covered. -/
def exv (w : V → ℝ) (I : Finset V) (v : V) : ℝ :=
  if hit G I v = ∅ then 0 else ∑ x ∈ hit G I v, w x - w v

theorem balance_sum (w : V → ℝ) (I : Finset V) : ∑ v with hit G I v = ∅, w v =
    ∑ v, w v - ∑ x ∈ I, cd G x * w x + ∑ v, exv (G := G) w I v := by
  have e : ∑ x ∈ I, (cd G x : ℝ) * w x = ∑ v, ∑ x ∈ hit G I v, w x := by
    have e1 : ∑ x ∈ I, (cd G x : ℝ) * w x = ∑ x ∈ I, ∑ v ∈ nb G x, w x :=
      sum_congr rfl fun x _ => by rw [sum_const, nsmul_eq_mul, cd]
    rw [e1]
    refine sum_comm' fun x v => ?_
    rw [mem_hit]
    exact ⟨fun h => ⟨⟨h.1, mem_nb_comm.1 h.2⟩, mem_univ _⟩, fun h => ⟨h.1.1, mem_nb_comm.1 h.1.2⟩⟩
  rw [e, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold exv
  split_ifs with h
  · rw [h]; simp
  · ring

/-! ### Single hits -/

/-- `x` is the only hit of `u`, with `x` in `T` and `u` outside. -/
def Down (I : Finset V) (x u : V) : Prop := hit G I u = {x} ∧ T x ∧ ¬ T u

/-- `x` is the only hit of `u`, with `u` in `T` and `x` outside. -/
def Up (I : Finset V) (x u : V) : Prop := hit G I u = {x} ∧ ¬ T x ∧ T u

/-- Reversing a single hit. -/
theorem reverse {k : ℕ} {I : Finset V} {x u : V} (hI : I ∈ ind G k) (h : hit G I u = {x}) :
    insert u (I.erase x) ∈ ind G k ∧ hit G (insert u (I.erase x)) x = {u} ∧
      (x ≠ u → insert x ((insert u (I.erase x)).erase u) = I) := by
  have hx : x ∈ hit G I u := h ▸ mem_singleton_self x
  obtain ⟨hxI, hxu⟩ := mem_hit.1 hx
  have kp : 0 < k := by rw [← (mem_ind.1 hI).2]; exact card_pos.2 ⟨x, hxI⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a1, a2⟩ := erase_ind hI hxI
  have a3 : hit G (I.erase x) u = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨b1, b2⟩ := mem_hit.1 hy
    have : y ∈ hit G I u := mem_hit.2 ⟨mem_of_mem_erase b1, b2⟩
    rw [h, mem_singleton] at this
    exact ne_of_mem_erase b1 this
  obtain ⟨c1, c2⟩ := insert_ind a1 a3
  refine ⟨c1, ?_, fun hne => ?_⟩
  · ext y
    rw [mem_hit, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · have : y ∈ hit G (I.erase x) x := mem_hit.2 ⟨h1, h2⟩
        rw [a2] at this; exact absurd this (notMem_empty _)
    · rintro rfl
      exact ⟨Or.inl rfl, mem_nb_comm.1 hxu⟩
  · rw [erase_insert c2, insert_erase hxI]

theorem hc_reverse {I : Finset V} {x u : V} (hx : x ∈ I) (hT : T x) (hu : ¬ T u) :
    hc T (insert u (I.erase x)) = hc T I - 1 := by
  unfold hc
  rw [filter_insert, ite_eq_right hu, filter_erase, card_erase_of_mem (mem_filter.2 ⟨hx, hT⟩)]

theorem up_down (k : ℕ) (f : ℕ → ℝ) :
    ∑ I ∈ ind G k, ∑ x, ∑ u, (if Up (G := G) T I x u then f (hc T I) else 0) =
      ∑ I ∈ ind G k, ∑ x, ∑ u, (if Down (G := G) T I x u then f (hc T I - 1) else 0) := by
  have flat (P : Finset V → V → V → Prop) (g : Finset V → ℝ) :
      ∑ I ∈ ind G k, ∑ x, ∑ u, (if P I x u then g I else 0) =
      ∑ q ∈ (ind G k ×ˢ (univ : Finset (V × V))).filter (fun q => P q.1 q.2.1 q.2.2), g q.1 := by
    rw [sum_filter, sum_product]
    exact sum_congr rfl fun I _ => by rw [Fintype.sum_prod_type]
  rw [flat, flat (Down (G := G) T) (fun I => f (hc T I - 1))]
  symm
  have ne {x u : V} (h1 : T x) (h2 : ¬ T u) : x ≠ u := fun h => h2 (h ▸ h1)
  refine sum_nbij' (fun q => (insert q.2.2 (q.1.erase q.2.1), q.2.2, q.2.1))
    (fun q => (insert q.2.2 (q.1.erase q.2.1), q.2.2, q.2.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, x, u⟩ hq
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hq
    obtain ⟨c1, c2, _⟩ := reverse (mem_product.1 h1).1 h2
    exact mem_filter.2 ⟨mem_product.2 ⟨c1, mem_univ _⟩, c2, h4, h3⟩
  · rintro ⟨I, x, u⟩ hq
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hq
    obtain ⟨c1, c2, _⟩ := reverse (mem_product.1 h1).1 h2
    exact mem_filter.2 ⟨mem_product.2 ⟨c1, mem_univ _⟩, c2, h4, h3⟩
  · rintro ⟨I, x, u⟩ hq
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hq
    simp only [(reverse (mem_product.1 h1).1 h2).2.2 (ne h3 h4)]
  · rintro ⟨I, x, u⟩ hq
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hq
    simp only [(reverse (mem_product.1 h1).1 h2).2.2 (ne h4 h3).symm]
  · rintro ⟨I, x, u⟩ hq
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hq
    have hx : x ∈ hit G I u := by
      have h2' : hit G I u = {x} := h2
      rw [h2']; exact mem_singleton_self x
    simp only [hc_reverse T (mem_hit.1 hx).1 h3 h4]

/-- Splitting the excess into multiple and single hits. -/
theorem excess_split (I : Finset V) : ∑ v, exv (G := G) (wt2 T U W I) I v =
    ∑ v, (if 2 ≤ (hit G I v).card then exv (G := G) (wt2 T U W I) I v else 0) +
      ∑ x, ∑ u, (if Up (G := G) T I x u then W (hc T I) - U (hc T I) else 0) -
      ∑ x, ∑ u, (if Down (G := G) T I x u then W (hc T I) - U (hc T I) else 0) := by
  rw [sum_comm (f := fun x u => if Up (G := G) T I x u then W (hc T I) - U (hc T I) else 0),
    sum_comm (f := fun x u => if Down (G := G) T I x u then W (hc T I) - U (hc T I) else 0),
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rcases Nat.lt_trichotomy (hit G I v).card 1 with h | h | h
  · have h0 : hit G I v = ∅ := card_eq_zero.1 (by omega)
    have n (x : V) : ({x} : Finset V) ≠ ∅ := singleton_ne_empty x
    simp [exv, Up, Down, h0, (n _).symm]
  · obtain ⟨y, hy⟩ := card_eq_one.1 h
    have h2 : ¬ 2 ≤ (hit G I v).card := by omega
    have s1 (Q : V → Prop) (P : Prop) (hQ : ∀ x, Q x ↔ x = y ∧ P) (r : ℝ) :
        ∑ x, (if Q x then r else 0) = if P then r else 0 := by
      rw [sum_eq_single_of_mem y (mem_univ _)]
      · simp [hQ]
      · intro x _ hx
        exact ite_eq_right fun h => hx ((hQ x).1 h).1
    have sy (x : V) : ({y} : Finset V) = {x} ↔ x = y := by
      rw [singleton_inj]; exact eq_comm
    rw [ite_eq_right h2,
      s1 (fun x => Up (G := G) T I x v) (¬ T y ∧ T v) (fun x => by
        unfold Up; rw [hy, sy]
        exact and_congr_right fun h => by rw [h]),
      s1 (fun x => Down (G := G) T I x v) (T y ∧ ¬ T v) (fun x => by
        unfold Down; rw [hy, sy]
        exact and_congr_right fun h => by rw [h]),
      exv, ite_eq_right (by rw [hy]; simp), hy, sum_singleton]
    unfold wt2
    by_cases a : T y <;> by_cases b : T v <;> simp [a, b]
  · have n (x : V) : hit G I v ≠ {x} := fun e => by rw [e, card_singleton] at h; omega
    simp [Up, Down, n, show 2 ≤ (hit G I v).card from h]

end FixedSize.TwoClass
