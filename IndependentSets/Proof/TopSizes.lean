import IndependentSets.Variance

/-! The two largest sizes of an independent set. The variable x is a reciprocal activity,
so that the law at activities w/x becomes polynomial in x and can be differentiated at x = 0.
The result is restated in HardCoreTop.lean. -/

open Finset Filter Topology
noncomputable section
namespace TopSizes
variable {α : Type*} (A : Finset α) (n : α → ℕ) (m : α → ℝ)

/-- Finite generating sum for a natural-valued statistic. -/
def poly (x : ℝ) := ∑ i ∈ A, m i * x ^ n i
def slopeP (x : ℝ) := ∑ i ∈ A, m i * ((n i : ℝ) * x ^ (n i - 1))
def timesN (i : α) := m i * (n i : ℝ)
def mean (x : ℝ) := poly A n (timesN n m) x / poly A n m x
def spread (x : ℝ) :=
  poly A n (timesN n (timesN n m)) x / poly A n m x - mean A n m x ^ 2

theorem poly_deriv (x : ℝ) : HasDerivAt (poly A n m) (slopeP A n m x) x := by
  unfold poly slopeP
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow (n i) x).const_mul (m i)

theorem mul_slope (x : ℝ) : x * slopeP A n m x = poly A n (timesN n m) x := by
  rw [slopeP, mul_sum, poly]
  apply sum_congr rfl
  intro i _
  unfold timesN
  cases n i with
  | zero => simp
  | succ k => simp only [Nat.succ_sub_one, pow_succ]; ring

theorem mean_deriv {x : ℝ} (h : 0 < poly A n m x) :
    HasDerivAt (mean A n m)
      ((slopeP A n (timesN n m) x * poly A n m x -
        poly A n (timesN n m) x * slopeP A n m x) / poly A n m x ^ 2) x :=
  (poly_deriv A n (timesN n m) x).div (poly_deriv A n m x) h.ne'

theorem tilted {x : ℝ} (hx : 0 < x) (h : 0 < poly A n m x) :
    HasDerivAt (mean A n m) (spread A n m x / x) x := by
  convert mean_deriv A n m h using 1
  unfold spread mean
  rw [← mul_slope, ← mul_slope A n m]
  field_simp

def level (k : ℕ) := ∑ i ∈ A with n i = k, m i

theorem poly_zero : poly A n m 0 = level A n m 0 := by
  rw [poly, level, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases e : n i = 0 <;> simp [e, zero_pow]

theorem mean_origin (h : 0 < level A n m 0) :
    mean A n m 0 = 0 ∧ HasDerivAt (mean A n m) (level A n m 1 / level A n m 0) 0 := by
  have e : poly A n (timesN n m) 0 = 0 := by rw [← mul_slope, zero_mul]
  have d : slopeP A n (timesN n m) 0 = level A n m 1 := by
    rw [slopeP, level, sum_filter]
    apply sum_congr rfl
    intro i _
    unfold timesN
    match n i with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp
  refine ⟨by rw [mean, e, zero_div], ?_⟩
  convert mean_deriv A n m (x := 0) (by rwa [poly_zero]) using 1
  rw [e, d, poly_zero]
  field_simp
  ring

theorem poly_pos (hm : ∀ i ∈ A, 0 ≤ m i) (h : 0 < level A n m 0)
    {x : ℝ} (hx : 0 ≤ x) : 0 < poly A n m x := by
  apply lt_of_lt_of_le h
  rw [level, sum_filter, poly]
  apply sum_le_sum
  intro i hi
  split
  next e => simp [e]
  next => exact mul_nonneg (hm i hi) (pow_nonneg hx _)

end TopSizes

namespace TopSizes
open Set
theorem increasing {f : ℝ → ℝ} (h0 : ContinuousAt f 0)
    (hd : ∀ x : ℝ, 0 < x → ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    MonotoneOn f (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with e|e
    · exact e ▸ h0.continuousWithinAt
    · exact (hd x e).choose_spec.1.continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun x hx => (hd x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    obtain ⟨d, h, h'⟩ := hd x hx
    rwa [h.deriv]

theorem endpoint {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0)
    (hm : MonotoneOn f (Ici 0)) : 0 ≤ d := by
  rw [← h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))]
  exact hm.derivWithin_nonneg

end TopSizes
open Finset DaviesKangOccupancy
open scoped Classical
noncomputable section
namespace TopSizes
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (r : ℕ)

def sets := univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
def coeff (k : ℕ) := level (sets G) Finset.card (wt w) k
def deficit (I : Finset V) := r - I.card
def closed (v : V) := w v + ∑ u ∈ G.neighborFinset v, w u
def revZ := poly (sets G) (deficit r) (wt w)
def loss := mean (sets G) (deficit r) (wt w)
def fluct := spread (sets G) (deficit r) (wt w)
def target (x : ℝ) := ∑ v, w v / (x + closed G w v)^2
def model (x : ℝ) := ∑ v, w v / closed G w v * (x / (x + closed G w v))
def gap (x : ℝ) := loss G w r x - model G w x

/-- The highest level of nonzero mass, allowing zero vertex weights. -/
structure Rank : Prop where
  nn : ∀ i, 0 ≤ w i
  cap : ∀ I ∈ sets G, wt w I ≠ 0 → I.card ≤ r
  top : 0 < coeff G w r

variable {G w r}
theorem Rank.levels (h : Rank G w r) (k : ℕ) :
    level (sets G) (deficit r) (wt w) k =
      if k ≤ r then coeff G w (r-k) else 0 := by
  unfold coeff level
  rw [sum_filter]
  split
  next hk =>
    rw [sum_filter]
    apply sum_congr rfl
    intro I hi
    by_cases e : wt w I = 0
    · simp [e]
    have a := h.cap I hi e
    simp only [deficit, show r - I.card = k ↔ I.card = r - k by omega]
  next hk =>
    apply sum_eq_zero
    intro I _
    exact ite_eq_right (by unfold deficit; omega)

theorem Rank.origin (h : Rank G w r) :
    0 < level (sets G) (deficit r) (wt w) 0 := by
  simpa [h.levels] using h.top

theorem Rank.pos (h : Rank G w r) {x : ℝ} (hx : 0 ≤ x) : 0 < revZ G w r x :=
  poly_pos _ _ _ (fun I _ => wt_nonneg h.nn I) h.origin hx

theorem model_deriv (hw : ∀ i, 0 ≤ w i) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (model G w) (target G w x) x := by
  unfold model target
  apply HasDerivAt.fun_sum
  intro i _
  rcases (hw i).eq_or_lt with e|e
  · simp only [← e, zero_div, zero_mul]
    exact hasDerivAt_const _ _
  have hs : 0 < closed G w i := add_pos_of_pos_of_nonneg e (sum_nonneg fun j _ => hw j)
  have he := (add_pos_of_nonneg_of_pos hx hs).ne'
  convert ((hasDerivAt_id' x).div ((hasDerivAt_id' x).add_const (closed G w i)) he).const_mul
    (w i / closed G w i) using 1
  field_simp
  ring

def scaled (w : V → ℝ) (x : ℝ) (i : V) := w i / x
theorem scaled_mass (h : Rank G w r) {x : ℝ} (hx : 0 < x) (I : Finset V) (hi : I ∈ sets G) :
    wt (scaled w x) I * x ^ r = wt w I * x ^ deficit r I := by
  simp only [wt, scaled, prod_div_distrib, prod_const]
  by_cases e : wt w I = 0
  · unfold wt at e
    simp [e]
  have hp : x ^ r = x ^ I.card * x ^ deficit r I := by
    rw [← pow_add, deficit, Nat.add_sub_of_le (h.cap I hi e)]
  rw [hp]
  field_simp

def raw (G : SimpleGraph V) (w : V → ℝ) (j : ℕ) :=
  ∑ I ∈ sets G, (I.card : ℝ)^j * wt w I

/-- Convert the first two deficit moments to ordinary size moments. -/
theorem moments (h : Rank G w r) {x : ℝ} (hx : 0 < x) :
    let a := raw G (scaled w x) 0
    let b := raw G (scaled w x) 1
    let c := raw G (scaled w x) 2
    revZ G w r x = a * x^r ∧
    poly (sets G) (deficit r) (timesN (deficit r) (wt w)) x = (r*a-b) * x^r ∧
    poly (sets G) (deficit r) (timesN (deficit r) (timesN (deficit r) (wt w))) x =
      ((r:ℝ)^2*a-2*r*b+c) * x^r := by
  dsimp only [revZ, poly, raw, timesN]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_mul]
  refine ⟨?_, ?_, ?_⟩ <;> apply sum_congr rfl <;> intro I hi
  all_goals
    have e := scaled_mass h hx I hi
    by_cases z : wt w I = 0
    · rw [z, zero_mul] at e
      have ez := (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ hx.ne')
      simp [z, ez]
    · have d : (deficit r I : ℝ) = r - (I.card : ℝ) := Nat.cast_sub (h.cap I hi z)
      simp only [d, pow_zero, pow_one]
      first
      | exact (by rw [one_mul, e])
      | linear_combination ((I.card : ℝ) - r) * e
      | linear_combination -((r:ℝ) - I.card)^2 * e

theorem fluct_raw (h : Rank G w r) {x : ℝ} (hx : 0 < x) :
    fluct G w r x = raw G (scaled w x) 2 / raw G (scaled w x) 0 -
      (raw G (scaled w x) 1 / raw G (scaled w x) 0)^2 := by
  obtain ⟨a,b,c⟩ := moments h hx
  have hp := h.pos hx.le
  rw [a] at hp
  have ha := left_ne_zero_of_mul hp.ne'
  unfold fluct spread mean
  unfold revZ at a
  rw [c,b,a]
  field_simp
  ring

def nice (G : SimpleGraph V) (w : V → ℝ) :=
  let H := G.induce {i | 0 < w i}
  ∀ i j, H.Reachable i j → i ≠ j → H.Adj i j

theorem comparison (h : Rank G w r) {x : ℝ} (hx : 0 < x) :
    target G w x ≤ fluct G w r x / x ∧
    (fluct G w r x / x = target G w x ↔ nice G w) := by
  have hv := variance_weighted G (scaled w x) (fun i => div_nonneg (h.nn i) hx.le)
  have he : {i | 0 < scaled w x i} = {i | 0 < w i} := by
    ext i
    simp [scaled, lt_div_iff₀ hx]
  have hb : (∑ i, scaled w x i / (1 + (scaled w x i +
      ∑ j ∈ G.neighborFinset i, scaled w x j))^2) = target G w x * x := by
    rw [target, sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [scaled, ← sum_div, ← add_div, closed]
    rw [show 1 + (w i + ∑ j ∈ G.neighborFinset i, w j) / x =
      (x + (w i + ∑ j ∈ G.neighborFinset i, w j)) / x by rw [add_div x, div_self hx.ne']]
    rw [div_pow, div_div_eq_mul_div]
    field_simp
  dsimp only at hv
  rw [hb, he] at hv
  rw [le_div_iff₀ hx, div_eq_iff hx.ne', fluct_raw h hx]
  simp only [nice, raw, pow_zero, one_mul, pow_one, sets, wt]
  exact hv

def ratio (G : SimpleGraph V) (w : V → ℝ) (r : ℕ) :=
  (if 1 ≤ r then coeff G w (r-1) else 0) / coeff G w r

theorem gap_zero (h : Rank G w r) : gap G w r 0 = 0 ∧
    HasDerivAt (gap G w r) (ratio G w r - target G w 0) 0 := by
  obtain ⟨e,d⟩ := mean_origin _ _ _ h.origin
  rw [h.levels 1, h.levels 0, ite_eq_left (Nat.zero_le _), Nat.sub_zero] at d
  exact ⟨by simp [gap, loss, e, model], d.sub (model_deriv h.nn le_rfl)⟩

theorem gap_mono (h : Rank G w r) : MonotoneOn (gap G w r) (Set.Ici 0) := by
  apply increasing (gap_zero h).2.continuousAt
  intro x hx
  exact ⟨_, (tilted _ _ _ hx (h.pos hx.le)).sub (model_deriv h.nn hx.le),
    sub_nonneg.mpr (comparison h hx).1⟩

/-- The right derivative of the deficit gap at zero is nonnegative. -/
theorem top_ratio (h : Rank G w r) :
    (∑ i, w i / closed G w i ^ 2) ≤ ratio G w r := by
  simpa [target] using sub_nonneg.mp (endpoint (gap_zero h).2 (gap_mono h))

theorem cluster_ratio (h : Rank G w r) (hc : nice G w) :
    ratio G w r = ∑ i, w i / closed G w i ^ 2 := by
  apply le_antisymm _ (top_ratio h)
  have d := (gap_zero h).2.neg
  have hm := increasing d.continuousAt (by
    intro x hx
    refine ⟨_, ((tilted _ _ _ hx (h.pos hx.le)).sub (model_deriv h.nn hx.le)).neg, ?_⟩
    exact neg_nonneg.mpr (sub_nonpos.mpr ((comparison h hx).2.mpr hc).le))
  simpa [target] using sub_nonpos.mp (neg_nonneg.mp (endpoint d hm))

theorem rank_positive (G : SimpleGraph V) (hw : ∀ i, 0 < w i) :
    Rank G w G.indepNum := by
  refine ⟨fun i => (hw i).le, fun I hi _ => ?_, ?_⟩
  · exact (mem_filter.mp hi).2.card_le_indepNum
  · obtain ⟨I, hi⟩ := G.exists_isNIndepSet_indepNum
    exact sum_pos' (fun J _ => (wt_pos hw J).le)
      ⟨I, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi.1⟩, hi.2⟩, wt_pos hw I⟩

theorem graph_top (G : SimpleGraph V) (hw : ∀ i, 0 < w i) (hr : 0 < G.indepNum) :
    (∑ i, w i / closed G w i ^ 2) ≤ coeff G w (G.indepNum-1) / coeff G w G.indepNum := by
  simpa [ratio, show 1 ≤ G.indepNum from hr] using top_ratio (rank_positive G hw)

theorem unit_top [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : 0 < G.indepNum) :
    (∑ i, 1 / ((G.degree i : ℝ) + 1)^2) ≤
      (((sets G).filter fun I => I.card = G.indepNum-1).card : ℝ) /
      (((sets G).filter fun I => I.card = G.indepNum).card : ℝ) := by
  have a := graph_top G (w := fun _ => 1) (fun _ => one_pos) hr
  have s (i : V) : closed G (fun _ => 1) i = (G.degree i : ℝ) + 1 := by
    unfold closed
    simp [SimpleGraph.card_neighborFinset_eq_degree, add_comm]
    unfold SimpleGraph.degree
    congr 1
    ext j
    simp
  simpa [s, coeff, level, wt] using a

theorem top_cross (hw : ∀ i, 0 ≤ w i) (hr : 0 < r)
    (cap : ∀ I ∈ sets G, wt w I ≠ 0 → I.card ≤ r) :
    (∑ i, w i / closed G w i ^ 2) * coeff G w r ≤ coeff G w (r-1) := by
  have hn (k : ℕ) : 0 ≤ coeff G w k := sum_nonneg fun I _ => wt_nonneg hw I
  rcases (hn r).eq_or_lt with e|e
  · rw [← e, mul_zero]
    exact hn _
  have a := top_ratio (G := G) (w := w) (r := r) ⟨hw, cap, e⟩
  rw [ratio, ite_eq_left (show 1 ≤ r from hr), le_div_iff₀ e] at a
  exact a

end TopSizes
