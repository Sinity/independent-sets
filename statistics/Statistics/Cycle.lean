import Statistics.Score
import Statistics.Transfer
import Statistics.RowBound

/-!
# Even cycles, with activities that may vanish

A path is an even cycle on which one or two activities are zero, so `cycle_main` also covers paths.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
namespace Cyc

variable {N : ℕ}

/-- transition probability from the state `a` of `i` to the state `b` of `i + 1`. -/
def tk (θ : ℝ) (a b : Bool) : ℝ := if a then (if b then 0 else 1) else (if b then θ else 1 - θ)

/-- the innovation on the edge from `i` to `i + 1`. -/
def mk (θ : ℝ) (a b : Bool) : ℝ := if a then 0 else (if b then 1 - θ else -θ)

/-- membership as a truth value. -/
def bi (I : Finset (Fin (N + 1))) (i : Fin (N + 1)) : Bool := decide (i ∈ I)

theorem bi_true {I : Finset (Fin (N + 1))} {i : Fin (N + 1)} : bi I i = true ↔ i ∈ I := by
  simp [bi]

/-- unnormalized weight of a set of states. -/
def om (θ : Fin (N + 1) → ℝ) (I : Finset (Fin (N + 1))) : ℝ :=
  ∏ i, tk (θ i) (bi I i) (bi I (i + 1))

/-- the corresponding linear functional. -/
def L (θ : Fin (N + 1) → ℝ) (g : Finset (Fin (N + 1)) → ℝ) : ℝ := ∑ I, om θ I * g I

/-- innovation as a function of the set. -/
def mi (θ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (I : Finset (Fin (N + 1))) : ℝ :=
  mk (θ i) (bi I i) (bi I (i + 1))

variable (θ : Fin (N + 1) → ℝ)

theorem L_add (g h : Finset (Fin (N + 1)) → ℝ) :
    L θ (fun I => g I + h I) = L θ g + L θ h := by
  simp only [L, mul_add, sum_add_distrib]

theorem L_mul (c : ℝ) (g : Finset (Fin (N + 1)) → ℝ) : L θ (fun I => c * g I) = c * L θ g := by
  simp only [L, mul_sum]
  exact sum_congr rfl fun I _ => by ring

theorem L_sum (g : Fin (N + 1) → Finset (Fin (N + 1)) → ℝ) :
    L θ (fun I => ∑ i, g i I) = ∑ i, L θ (g i) := by
  simp only [L, mul_sum]
  exact sum_comm

theorem L_congr {g h : Finset (Fin (N + 1)) → ℝ} (H : ∀ I, om θ I ≠ 0 → g I = h I) :
    L θ g = L θ h := by
  apply sum_congr rfl
  intro I _
  by_cases h0 : om θ I = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [H I h0]

theorem om_ne {I : Finset (Fin (N + 1))} (h : om θ I ≠ 0) (i : Fin (N + 1)) :
    tk (θ i) (bi I i) (bi I (i + 1)) ≠ 0 := fun h0 => h (prod_eq_zero (mem_univ i) h0)

/-- Expectations of products of different innovations. -/
theorem L_prod (T : Finset (Fin (N + 1))) :
    L θ (fun I => ∏ i ∈ T, mi θ i I) =
      (∏ i, if i ∈ T then (0 : ℝ) else 1) + ∏ i, -θ i * (if i ∈ T then 1 - θ i else 1) := by
  rw [← cyc_trace N (fun i a b => tk (θ i) a b * (if i ∈ T then mk (θ i) a b else 1)) _ _
    (fun i => θ i * (if i ∈ T then 1 - θ i else 1))]
  · unfold L
    refine Fintype.sum_equiv
      { toFun := fun I => bi I
        invFun := fun s => univ.filter (fun i => s i = true)
        left_inv := fun I => by ext i; simp [bi]
        right_inv := fun s => by funext i; simp [bi] } _ _ (fun I => ?_)
    simp only [Equiv.coe_fn_mk, prod_mul_distrib]
    rw [om, prod_ite_mem, univ_inter]
    rfl
  · intro i a
    by_cases h : i ∈ T <;> cases a <;> simp [h, tk, mk]
    ring
  · intro i a
    by_cases h : i ∈ T <;> cases a <;> simp [h, tk, mk, ib]

section values
variable (heven : Even (N + 1))
include heven

theorem prod_neg_even (f : Fin (N + 1) → ℝ) : ∏ i, -f i = ∏ i, f i := by
  have : ∀ i, -f i = (-1) * f i := fun i => by ring
  simp_rw [this]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, heven.neg_one_pow, one_mul]

theorem L_one : L θ (fun _ => 1) = 1 + ∏ i, θ i := by
  have h := L_prod θ ∅
  simp only [prod_empty, notMem_empty, ite_false, prod_const_one, mul_one] at h
  rw [h, prod_neg_even heven]

theorem L_mi (i : Fin (N + 1)) : L θ (mi θ i) = (∏ k, θ k) * (1 - θ i) := by
  have h := L_prod θ {i}
  simp only [prod_singleton, mem_singleton] at h
  rw [show L θ (mi θ i) = L θ (fun I => mi θ i I) from rfl, h,
    prod_eq_zero (mem_univ i) (by simp), zero_add, prod_mul_distrib, prod_neg_even heven,
    prod_ite_eq' univ i (fun k => 1 - θ k)]
  simp

theorem L_mi_mi {i j : Fin (N + 1)} (hij : i ≠ j) :
    L θ (fun I => mi θ i I * mi θ j I) = (∏ k, θ k) * ((1 - θ i) * (1 - θ j)) := by
  have h := L_prod θ {i, j}
  simp only [prod_pair hij] at h
  rw [h, prod_eq_zero (mem_univ i) (by simp), zero_add, prod_mul_distrib, prod_neg_even heven,
    prod_ite_mem, univ_inter, prod_pair hij]

/-- indicator of `i ∈ I`. -/
def ind (i : Fin (N + 1)) (I : Finset (Fin (N + 1))) : ℝ := if i ∈ I then 1 else 0

omit heven in
theorem ind_step {I : Finset (Fin (N + 1))} (h : om θ I ≠ 0) (i : Fin (N + 1)) :
    ind (i + 1) I + θ i * ind i I = mi θ i I + θ i := by
  have h1 := om_ne θ h i
  unfold ind mi
  by_cases ha : i ∈ I <;> by_cases hb : i + 1 ∈ I <;>
    simp [bi, ha, hb, tk, mk] at h1 ⊢

omit heven in
theorem mi_sq (i : Fin (N + 1)) (I : Finset (Fin (N + 1))) :
    mi θ i I * mi θ i I = (1 - 2 * θ i) * mi θ i I + (θ i * (1 - θ i)) * (1 + (-1) * ind i I) := by
  unfold ind mi
  by_cases ha : i ∈ I <;> by_cases hb : i + 1 ∈ I <;> simp [bi, ha, hb, mk] <;> ring

variable (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i < 1) {p : Fin (N + 1) → ℝ}
  (hp : ∀ i, p (i + 1) = θ i * (1 - p i))
include hθ0 hθ1 hp

theorem L_ind (i : Fin (N + 1)) : L θ (ind i) = p i + (∏ k, θ k) * (1 - p i) := by
  set r := ∏ k, θ k with hr
  have step : ∀ i, L θ (ind (i + 1)) = r * (1 - θ i) + θ i * (1 + r) - θ i * L θ (ind i) := by
    intro i
    have e : L θ (fun I => ind (i + 1) I + θ i * ind i I) = L θ (fun I => mi θ i I + θ i * 1) :=
      L_congr θ fun I hI => by rw [mul_one]; exact ind_step θ hI i
    rw [L_add, L_add, L_mul, L_mul, L_one θ heven] at e
    have := L_mi θ heven i
    have e2 : L θ (fun I => mi θ i I) = L θ (mi θ i) := rfl
    have e3 : L θ (fun I => ind (i + 1) I) = L θ (ind (i + 1)) := rfl
    have e4 : L θ (fun I => ind i I) = L θ (ind i) := rfl
    rw [e2, e3, e4, this] at e
    linarith
  have := recursion_unique (fun j : Fin (N + 1) => j - 1) (fun j => -θ (j - 1))
    (fun j => L θ (ind j) - (p j + r * (1 - p j)))
    (fun j => by rw [abs_neg, abs_of_nonneg (hθ0 _)]; exact hθ1 _) (fun j => by
      have h1 := step (j - 1)
      have h2 := hp (j - 1)
      rw [sub_add_cancel] at h1 h2
      rw [h1, h2]; ring) i
  linarith

theorem L_mi_sq (i : Fin (N + 1)) :
    L θ (fun I => mi θ i I * mi θ i I) = (∏ k, θ k) * ((1 - θ i) * (1 - θ i)) +
      (1 - ∏ k, θ k) * (θ i * (1 - θ i) * (1 - p i)) := by
  simp_rw [mi_sq θ i]
  rw [L_add, L_mul, L_mul, L_add, L_mul, L_one θ heven]
  have e2 : L θ (fun I => mi θ i I) = L θ (mi θ i) := rfl
  have e4 : L θ (fun I => ind i I) = L θ (ind i) := rfl
  rw [e2, e4, L_mi θ heven, L_ind θ heven hθ0 hθ1 hp]
  ring

/-- The variance of a score under the cyclic law. -/
theorem L_variance (w W : Fin (N + 1) → ℝ) (hW : ∀ i, W i + θ i * W (i + 1) = w i) :
    (1 - ∏ k, θ k) * ((∑ i, W (i + 1) ^ 2 * (θ i * (1 - θ i) * (1 - p i))) / (1 + ∏ k, θ k)) ≤
      L θ (fun I => (∑ v ∈ I, w v) ^ 2) / L θ (fun _ => 1) -
        (L θ (fun I => ∑ v ∈ I, w v) / L θ (fun _ => 1)) ^ 2 := by
  set r := ∏ k, θ k with hr
  have hr0 : 0 ≤ r := prod_nonneg fun i _ => hθ0 i
  set U : Fin (N + 1) → ℝ := fun i => W (i + 1) with hU
  set κ := ∑ i, U i * θ i with hκ
  let M : Finset (Fin (N + 1)) → ℝ := fun I => ∑ i, U i * mi θ i I
  have hf : ∀ I, om θ I ≠ 0 → ∑ v ∈ I, w v = M I + κ := by
    intro I hI
    have h1 : ∑ v ∈ I, w v = ∑ i, w i * ind i I := by
      simp [ind, sum_ite_mem]
    have h2 : ∑ i, W i * ind i I = ∑ i, W (i + 1) * ind (i + 1) I :=
      (Equiv.sum_comp (Equiv.addRight (1 : Fin (N + 1))) (fun i => W i * ind i I)).symm
    have h3 : ∑ i, w i * ind i I = ∑ i, W i * ind i I + ∑ i, U i * (θ i * ind i I) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← hW i]; ring
    rw [h1, h3, h2, ← sum_add_distrib, hκ, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have := ind_step θ hI i
    simp only [hU]
    linear_combination W (i + 1) * this
  have hA := L_one θ heven
  rw [← hr] at hA
  have hA0 : 0 < 1 + r := by linarith
  set q := ∑ i, U i * (1 - θ i) with hq
  have hM : L θ M = r * q := by
    change L θ (fun I => ∑ i, U i * mi θ i I) = _
    rw [L_sum, hq, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [L_mul, show L θ (fun I => mi θ i I) = L θ (mi θ i) from rfl, L_mi θ heven]
    ring
  set E := ∑ i, U i ^ 2 * (θ i * (1 - θ i) * (1 - p i)) with hE
  have hM2 : L θ (fun I => M I ^ 2) = (1 - r) * E + r * q ^ 2 := by
    have e : ∀ I, M I ^ 2 = ∑ i, ∑ j, (U i * U j) * (mi θ i I * mi θ j I) := by
      intro I
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp_rw [e]
    rw [L_sum]
    have e2 : ∀ i, L θ (fun I => ∑ j, (U i * U j) * (mi θ i I * mi θ j I)) =
        ∑ j, ((U i * U j) * (r * ((1 - θ i) * (1 - θ j))) +
          if j = i then U i ^ 2 * ((1 - r) * (θ i * (1 - θ i) * (1 - p i))) else 0) := by
      intro i
      rw [L_sum]
      apply sum_congr rfl
      intro j _
      rw [L_mul]
      by_cases h : j = i
      · subst h
        rw [L_mi_sq θ heven hθ0 hθ1 hp, if_pos rfl]; ring
      · rw [L_mi_mi θ heven (Ne.symm h), if_neg h, add_zero]
    simp_rw [e2, sum_add_distrib, sum_ite_eq' univ, mem_univ, ite_true]
    rw [add_comm, hE, mul_sum, hq, sq, sum_mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => by ring
    · apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
  have hL1 : L θ (fun I => ∑ v ∈ I, w v) = r * q + κ * (1 + r) := by
    rw [L_congr θ (h := fun I => M I + κ * 1) (fun I hI => by rw [mul_one]; exact hf I hI),
      L_add, L_mul, hA]
    rw [show L θ (fun I => M I) = L θ M from rfl, hM]
  have hL2 : L θ (fun I => (∑ v ∈ I, w v) ^ 2) =
      (1 - r) * E + r * q ^ 2 + 2 * κ * (r * q) + κ ^ 2 * (1 + r) := by
    rw [L_congr θ (h := fun I => (M I ^ 2 + (2 * κ) * M I) + κ ^ 2 * 1)
      (fun I hI => by rw [hf I hI]; ring), L_add, L_add, L_mul, L_mul, hA, hM2]
    rw [show L θ (fun I => M I) = L θ M from rfl, hM]
  rw [hA, hL1, hL2, ← sub_nonneg]
  have e : ((1 - r) * E + r * q ^ 2 + 2 * κ * (r * q) + κ ^ 2 * (1 + r)) / (1 + r) -
      ((r * q + κ * (1 + r)) / (1 + r)) ^ 2 - (1 - r) * (E / (1 + r)) =
      r * q ^ 2 / (1 + r) ^ 2 := by
    field_simp
    ring
  rw [e]; positivity

end values

/-! ### the hard-core model on the cycle -/

section model
variable {G : SimpleGraph (Fin (N + 1))} (hG : ∀ u v, G.Adj u v ↔ v = u + 1 ∨ u = v + 1)
  {x η : Fin (N + 1) → ℝ} (hη0 : ∀ i, 0 ≤ η i) (hη : ∀ i, η i * (1 + η (i + 1)) = x i)
include hG hη0 hη

theorem S_eq_L (f : Finset (Fin (N + 1)) → ℝ) :
    S G x (fun _ => True) f =
      (∏ i, (1 + η (i + 1))) * L (fun i => η (i + 1) / (1 + η (i + 1))) f := by
  rw [S_def, L, mul_sum]
  apply sum_congr rfl
  intro I _
  have hpos : ∀ i, 0 < 1 + η i := fun i => by have := hη0 i; linarith
  by_cases hI : Indep G I
  · simp only [hI, and_self, ite_true]
    rw [← mul_assoc]
    congr 1
    rw [om, ← prod_mul_distrib, wt]
    have e1 : ∏ i ∈ I, x i = (∏ i, if i ∈ I then 1 + η (i + 1) else 1) *
        ∏ i, if i ∈ I then η i else 1 := by
      rw [← prod_mul_distrib]
      have : ∏ i ∈ I, x i = ∏ i, if i ∈ I then x i else 1 := by rw [prod_ite_mem, univ_inter]
      rw [this]
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ I
      · simp only [h, ite_true]; rw [← hη i]; ring
      · simp [h]
    have e2 : (∏ i, if i ∈ I then η i else 1) = ∏ i, if i + 1 ∈ I then η (i + 1) else 1 :=
      (Equiv.prod_comp (Equiv.addRight (1 : Fin (N + 1))) (fun i => if i ∈ I then η i else 1)).symm
    rw [e1, e2, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have h1 := (hpos (i + 1)).ne'
    by_cases ha : i ∈ I <;> by_cases hb : i + 1 ∈ I
    · exact (hI i ha _ hb ((hG _ _).2 (Or.inl rfl))).elim
    all_goals simp [bi, ha, hb, tk]
    all_goals field_simp
    ring
  · simp only [hI, false_and, ite_false]
    have : ∃ i, i ∈ I ∧ i + 1 ∈ I := by
      unfold Indep at hI
      push Not at hI
      obtain ⟨u, hu, v, hv, huv⟩ := hI
      rcases (hG u v).1 huv with rfl | rfl
      · exact ⟨u, hu, hv⟩
      · exact ⟨v, hv, hu⟩
    obtain ⟨i, h1, h2⟩ := this
    have h0 : om (fun i => η (i + 1) / (1 + η (i + 1))) I = 0 :=
      prod_eq_zero (mem_univ i) (by simp only [bi_true.2 h1, bi_true.2 h2, tk, ite_true])
    rw [h0]; ring

end model
end Cyc
end DaviesKangOccupancy
