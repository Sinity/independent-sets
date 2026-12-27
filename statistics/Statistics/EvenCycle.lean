import Statistics.Cycle

/-!
# The bound on even cycles

`cycle_main`: on an even cycle with at least four vertices and activities `x ≥ 0` the gap is
nonnegative, and if it vanishes then the score vanishes on every three consecutive vertices of
positive activity.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
namespace Cyc

/-- Cauchy–Schwarz for one vertex. -/
theorem cauchy {A B θ W W' s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (hB : 0 < B ∨ θ = 0 ∧ 0 ≤ B) :
    s * (W + θ * W') ^ 2 ≤ (A + B) * (s / A * W ^ 2 + s * θ ^ 2 / B * W' ^ 2) := by
  rcases hB with hB | ⟨hθ, hB⟩
  · rw [← sub_nonneg]
    have e : (A + B) * (s / A * W ^ 2 + s * θ ^ 2 / B * W' ^ 2) - s * (W + θ * W') ^ 2 =
        s * (B * W - A * (θ * W')) ^ 2 / (A * B) := by
      field_simp
      ring
    rw [e]; positivity
  · subst hθ
    have e : (A + B) * (s / A * W ^ 2 + s * 0 ^ 2 / B * W' ^ 2) - s * (W + 0 * W') ^ 2 =
        B * s * W ^ 2 / A := by
      field_simp
      ring
    have : 0 ≤ B * s * W ^ 2 / A := by positivity
    linarith

/-- The two halves of an edge use up its share of the variance. -/
theorem edge_share {ρ η' c' s : ℝ} (hρ : 0 ≤ ρ) (hη : 0 ≤ η') (hc : 0 ≤ c') (hs : 0 ≤ s) :
    η' * (1 + c') / ((1 + ρ + η') * (s + 1 + c' + η' * (1 + c'))) +
      s * (η' / (1 + η')) ^ 2 / ((1 + ρ + η') * (η' * (1 + c') + s * (η' / (1 + η')))) ≤
      η' / (1 + η') * (1 - η' / (1 + η')) * ((1 + η') / (1 + ρ + η')) := by
  rcases hη.eq_or_lt with h | h
  · subst h; simp
  · apply le_of_eq
    have h1 : 0 < s + 1 + c' + η' * (1 + c') := by positivity
    have h2 : 0 < η' * (1 + c') + s * (η' / (1 + η')) := by positivity
    have h3 : η' * (1 + c') + s * (η' / (1 + η')) =
        η' / (1 + η') * (s + 1 + c' + η' * (1 + c')) := by field_simp; ring
    rw [h3]
    field_simp
    ring

theorem one_ne {M : ℕ} : (1 : Fin (M + 3 + 1)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

theorem two_ne {M : ℕ} : (1 : Fin (M + 3 + 1)) + 1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add] at this
  simp only [Fin.val_one, Fin.val_zero] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

section model
variable {M : ℕ} {G : SimpleGraph (Fin (M + 3 + 1))}
  (hG : ∀ u v, G.Adj u v ↔ v = u + 1 ∨ u = v + 1)
  {x : Fin (M + 3 + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)

omit x hx in
include hG in
theorem nb_cycle (i : Fin (M + 3 + 1)) : nb G i = {i - 1, i, i + 1} := by
  ext u
  rw [mem_nb, hG]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · left; rw [h, add_sub_cancel_right]
  · rintro (h | h | h)
    · right; right; rw [h, sub_add_cancel]
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

omit x hx in
theorem ne_succ (i : Fin (M + 3 + 1)) : i ≠ i + 1 := fun h => one_ne (left_eq_add.1 h)

omit x hx in
theorem ne_pred (i : Fin (M + 3 + 1)) : i - 1 ≠ i := fun h =>
  ne_succ (i - 1) (by rw [sub_add_cancel]; exact h)

omit x hx in
theorem pred_ne_succ (i : Fin (M + 3 + 1)) : i - 1 ≠ i + 1 := by
  intro h
  have : i = i + 1 + 1 := by rw [← h, sub_add_cancel]
  have h2 : i + (1 + 1) = i := by rw [← add_assoc]; exact this.symm
  exact two_ne (add_eq_left.1 h2)

include hG in
omit hx in
theorem sN_cycle (i : Fin (M + 3 + 1)) : sN G x i = x (i - 1) + x i + x (i + 1) := by
  rw [sN, nb_cycle hG, sum_insert (by simp [ne_pred i, pred_ne_succ i]), sum_pair (ne_succ i)]
  ring

include hx in
omit hG in
/-- Removing the left neighbor, and the odds of `i` when both neighbors are vacant. -/
theorem removal (i j k : Fin (M + 3 + 1)) (hjk : j ≠ k) (hnb : nb G i = {j, i, k}) (hij : i ≠ j)
    (hik : i ≠ k) :
    S G x (fun _ => True) (fun I => ind j I * ind k I) ≤
      x j * (S G x (fun _ => True) (ind k) -
        S G x (fun _ => True) (fun I => ind j I * ind k I)) ∧
    x i * (S G x (fun _ => True) (fun _ => 1) - S G x (fun _ => True) (ind j) -
        S G x (fun _ => True) (ind k) + S G x (fun _ => True) (fun I => ind j I * ind k I)) =
      (1 + x i) * S G x (fun _ => True) (ind i) := by
  have hi : ∀ i, S G x (fun _ => True) (ind i) = S G x (fun I => i ∈ I) (fun _ => 1) := by
    intro i
    have := S_ite G x (fun _ => True) (fun I => i ∈ I) (fun _ => 1)
    simp only [true_and] at this
    rw [← this]
    apply S_congr (fun _ _ => Iff.rfl)
    intro I _ _
    unfold ind
    by_cases h : i ∈ I <;> simp [h]
  have hjkS : S G x (fun _ => True) (fun I => ind j I * ind k I) =
      S G x (fun I => k ∈ I ∧ j ∈ I) (fun _ => 1) := by
    have := S_ite G x (fun _ => True) (fun I => k ∈ I ∧ j ∈ I) (fun _ => 1)
    simp only [true_and] at this
    rw [← this]
    apply S_congr (fun _ _ => Iff.rfl)
    intro I _ _
    unfold ind
    by_cases h1 : j ∈ I <;> by_cases h2 : k ∈ I <;> simp [h1, h2]
  constructor
  · have h1 := S_split G x (fun I => k ∈ I) (fun _ => 1) (fun I => j ∈ I)
    rw [hi, hjkS, h1, add_sub_cancel_right, S_insert G x (fun I => k ∈ I) (fun _ => 1) j]
    apply mul_le_mul_of_nonneg_left _ (hx j)
    apply S_le_of_imp hx
    · intro J _ hJ
      refine ⟨?_, fun h => disjoint_left.1 hJ.1 h (self_mem_nb G j)⟩
      exact ((@Finset.mem_insert _ (fun a b => Classical.propDecidable (a = b)) _ _ _).1
        hJ.2).resolve_left hjk.symm
    · intro _ _ _; exact zero_le_one
  · have h1 : S G x (fun _ => True) (fun I => (1 + (-1) * ind j I) * (1 + (-1) * ind k I)) =
        S G x (fun I => j ∉ I ∧ k ∉ I) (fun _ => 1) := by
      have := S_ite G x (fun _ => True) (fun I => j ∉ I ∧ k ∉ I) (fun _ => 1)
      simp only [true_and] at this
      rw [← this]
      apply S_congr (fun _ _ => Iff.rfl)
      intro I _ _
      unfold ind
      by_cases h1 : j ∈ I <;> by_cases h2 : k ∈ I <;> simp [h1, h2]
    have h2 : S G x (fun _ => True) (fun I => (1 + (-1) * ind j I) * (1 + (-1) * ind k I)) =
        S G x (fun _ => True) (fun _ => 1) - S G x (fun _ => True) (ind j) -
        S G x (fun _ => True) (ind k) + S G x (fun _ => True) (fun I => ind j I * ind k I) := by
      rw [← S_sub, ← S_sub, ← S_add]
      apply S_congr (fun _ _ => Iff.rfl)
      intro I _ _; ring
    have h3 := S_split G x (fun I => j ∉ I ∧ k ∉ I) (fun _ => 1) (fun I => i ∈ I)
    have h4 : S G x (fun I => (j ∉ I ∧ k ∉ I) ∧ i ∈ I) (fun _ => 1) = x i * Zv G x i := by
      rw [← S_mem]
      apply S_congr _ (fun _ _ _ => rfl)
      intro I hI
      refine ⟨fun h => h.2, fun h => ⟨⟨fun hj => ?_, fun hk => ?_⟩, h⟩⟩
      · have : j ∈ nb G i := by rw [hnb]; simp
        exact hI i h j hj ((mem_nb.1 this).resolve_left hij.symm)
      · have : k ∈ nb G i := by rw [hnb]; simp
        exact hI i h k hk ((mem_nb.1 this).resolve_left hik.symm)
    have h5 : S G x (fun I => (j ∉ I ∧ k ∉ I) ∧ i ∉ I) (fun _ => 1) = Zv G x i := by
      apply S_congr _ (fun _ _ _ => rfl)
      intro I _
      rw [hnb]
      simp only [disjoint_insert_right, disjoint_singleton_right]
      tauto
    rw [← h2, h1, h3, h4, h5, hi, S_mem]; ring

end model

/-- The inequality `hl` of `row_cycle`, from the formula for the marginals. -/
theorem removal_algebra {a b c s r D yi yj yk q : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < s)
    (hD : D = (1 + b) * (1 + c) + s)
    (hi : D * yi = s + r * (D - s)) (hj : D * yj = b * (1 + c) + r * (D - b * (1 + c)))
    (hk : D * yk = c * (1 + b) + r * (D - c * (1 + b)))
    (h1 : q ≤ a * (yk - q)) (h2 : s * (1 + r - yj - yk + q) = (1 + s) * yi) :
    r * ((1 + b) * (1 + c) + s) * (1 + a + s) ≤ (1 - r) * s * ((a - b) * c) := by
  have hD0 : 0 < D := by rw [hD]; positivity
  have hq : s * (D * q) = s * (b * c) + r * ((1 + b + s) * (1 + c + s)) := by
    have : s * (D * q) = (1 + s) * (D * yi) - s * (D * (1 + r)) + s * (D * yj) + s * (D * yk) := by
      linear_combination D * h2
    rw [this, hi, hj, hk, hD]; ring
  have h3 : (1 + a) * (s * (D * q)) ≤ a * (s * (D * yk)) := by
    have := mul_le_mul_of_nonneg_left h1 (mul_pos hs hD0).le
    linarith
  rw [hq, hk, hD] at h3
  nlinarith

set_option maxHeartbeats 1600000 in
theorem cycle_main {M : ℕ} {G : SimpleGraph (Fin (M + 3 + 1))}
    (hG : ∀ u v, G.Adj u v ↔ v = u + 1 ∨ u = v + 1) (heven : Even (M + 3 + 1))
    {x : Fin (M + 3 + 1) → ℝ} (hx : ∀ i, 0 ≤ x i) (w : Fin (M + 3 + 1) → ℝ) :
    0 ≤ gw G w x ∧ (gw G w x = 0 → ∀ i, 0 < x (i - 1) → 0 < x i → 0 < x (i + 1) →
      w (i - 1) = 0 ∧ w i = 0 ∧ w (i + 1) = 0) := by
  obtain ⟨ρ, hρ0, hρ⟩ := exists_message (fun i : Fin (M + 3 + 1) => i - 1) x hx
  obtain ⟨η, hη0, hη⟩ := exists_message (fun i : Fin (M + 3 + 1) => i + 1) x hx
  set θ : Fin (M + 3 + 1) → ℝ := fun i => η (i + 1) / (1 + η (i + 1)) with hθ
  have hη1 : ∀ i, 0 < 1 + η i := fun i => by linarith [hη0 i]
  have hθ0 : ∀ i, 0 ≤ θ i := fun i => div_nonneg (hη0 _) (hη1 _).le
  have hθ1 : ∀ i, θ i < 1 := fun i => by
    rw [hθ]; simp only; rw [div_lt_one (hη1 _)]; linarith
  obtain ⟨W, hW⟩ := exists_recursion (fun i : Fin (M + 3 + 1) => i + 1) θ w
    (fun i => by rw [abs_of_nonneg (hθ0 i)]; exact hθ1 i)
  -- the two forms of the local marginal
  have hDe : ∀ i, 0 < 1 + ρ i + η (i + 1) := fun i => by linarith [hρ0 i, hη0 (i + 1)]
  set p : Fin (M + 3 + 1) → ℝ := fun i => ρ i / (1 + ρ i + η (i + 1)) with hpd
  have hp : ∀ i, p (i + 1) = θ i * (1 - p i) := by
    intro i
    have h1 := hρ (i + 1)
    have h2 := hη (i + 1)
    simp only [add_sub_cancel_right] at h1
    have h3 := (hDe i).ne'
    have h4 := (hDe (i + 1)).ne'
    have h5 := (hη1 (i + 1)).ne'
    have e : θ i * (1 - p i) = η (i + 1) / (1 + ρ i + η (i + 1)) := by
      simp only [hpd, hθ]; field_simp; ring
    rw [e]
    simp only [hpd]
    rw [div_eq_div_iff h4 h3]
    linear_combination h1 - h2
  set r := ∏ k, θ k with hr
  have hr0 : 0 ≤ r := prod_nonneg fun i _ => hθ0 i
  have hr1 : r < 1 := by
    rw [hr, Fin.prod_univ_succ]
    have : ∏ i : Fin (M + 3), θ i.succ ≤ 1 := prod_le_one₀ (fun i _ => hθ0 _) (fun i _ => (hθ1 _).le)
    have h0 : 0 ≤ ∏ i : Fin (M + 3), θ i.succ := prod_nonneg fun i _ => hθ0 _
    nlinarith [hθ0 0, hθ1 0]
  have hS := S_eq_L hG hη0 hη
  set C := ∏ i, (1 + η (i + 1)) with hC
  have hC0 : 0 < C := prod_pos fun i _ => hη1 _
  have hL1 : L θ (fun _ => 1) = 1 + r := L_one θ heven
  have hvar := L_variance θ heven hθ0 hθ1 hp w W hW
  rw [← hr] at hvar
  have hvarf : varf (wscore w) G x = L θ (fun I => (∑ v ∈ I, w v) ^ 2) / L θ (fun _ => 1) -
        (L θ (fun I => ∑ v ∈ I, w v) / L θ (fun _ => 1)) ^ 2 := by
    rw [varf_score, Z, hS, hS, hS, mul_div_mul_left _ _ hC0.ne', mul_div_mul_left _ _ hC0.ne']
  rw [← hvarf] at hvar
  -- the split of the variance over the vertices
  set A : Fin (M + 3 + 1) → ℝ := fun i => rowA (x (i - 1)) (ρ (i - 1)) (η (i + 1)) (x i) with hA
  set B : Fin (M + 3 + 1) → ℝ := fun i => rowB (ρ (i - 1)) (η (i + 1)) (x i) (x (i + 1)) with hB
  have hA0 : ∀ i, 0 < A i := fun i => rowA_pos (hx _) (hρ0 _) (hη0 _) (hx _)
  have hB0 : ∀ i, 0 ≤ B i := fun i => rowB_nonneg (hρ0 _) (hη0 _) (hx _) (hx _)
  have hA' : ∀ i, A (i + 1) = (1 + ρ i + η (i + 1)) *
      (x i + 1 + η (i + 1 + 1) + η (i + 1) * (1 + η (i + 1 + 1))) := by
    intro i
    simp only [hA, rowA, add_sub_cancel_right]
    rw [← hη (i + 1)]
    have := (hη1 (i + 1 + 1)).ne'
    field_simp
  have hB' : ∀ i, B i = (1 + ρ i + η (i + 1)) *
      (η (i + 1) * (1 + η (i + 1 + 1)) + x i * θ i) := by
    intro i
    simp only [hB, rowB, hθ]
    rw [← hη (i + 1)]
    have h1 := hρ i
    have h2 : 0 < 1 + ρ (i - 1) := by linarith [hρ0 (i - 1)]
    have h3 := (hη1 (i + 1)).ne'
    have : ((1 + ρ (i - 1)) * (1 + η (i + 1)) + x i) / (1 + ρ (i - 1)) = 1 + ρ i + η (i + 1) := by
      rw [div_eq_iff h2.ne', ← h1]; ring
    rw [this, mul_div_assoc]
  have hBpos : ∀ i, 0 < η (i + 1) → 0 < B i := fun i h => by
    rw [hB' i]
    have := mul_pos h (hη1 (i + 1 + 1))
    have := mul_nonneg (hx i) (hθ0 i)
    exact mul_pos (hDe i) (by linarith)
  have hηpos : ∀ i, 0 < x i → 0 < η i := fun i h => by
    refine lt_of_le_of_ne (hη0 i) fun h0 => ?_
    have := hη i; rw [← h0, zero_mul] at this; linarith
  have hρpos : ∀ i, 0 < x i → 0 < ρ i := fun i h => by
    refine lt_of_le_of_ne (hρ0 i) fun h0 => ?_
    have := hρ i; rw [← h0, zero_mul] at this; linarith
  set q : Fin (M + 3 + 1) → ℝ := fun i => x i / A i * W i ^ 2 + x i * θ i ^ 2 / B i * W (i + 1) ^ 2
    with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i => by
    have := (hA0 i).le; have := hB0 i; have := hx i
    simp only [hq]; positivity
  have hcs : ∀ i, x i * w i ^ 2 ≤ (A i + B i) * q i := by
    intro i
    rw [← hW i]
    refine cauchy (hA0 i) (hx i) ?_
    rcases (hη0 (i + 1)).eq_or_lt with h | h
    · right; refine ⟨?_, hB0 i⟩; simp only [hθ, ← h, zero_div]
    · exact Or.inl (hBpos i h)
  have hsum : ∑ i, q i ≤ ∑ i, W (i + 1) ^ 2 * (θ i * (1 - θ i) * (1 - p i)) := by
    have e : ∑ i, q i = ∑ i, (x (i + 1) / A (i + 1) + x i * θ i ^ 2 / B i) * W (i + 1) ^ 2 := by
      simp only [hq, add_mul, sum_add_distrib]
      congr 1
      exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (M + 3 + 1)))
        (fun i => x i / A i * W i ^ 2)).symm
    rw [e]
    apply sum_le_sum
    intro i _
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h := edge_share (hρ0 i) (hη0 (i + 1)) (hη0 (i + 1 + 1)) (hx i)
    rw [hA' i, hB' i]
    have h1 : 1 - p i = (1 + η (i + 1)) / (1 + ρ i + η (i + 1)) := by
      simp only [hpd]; have := (hDe i).ne'; field_simp; ring
    rw [h1]
    have h2 : x (i + 1) = η (i + 1) * (1 + η (i + 1 + 1)) := (hη _).symm
    rw [h2]
    exact h
  -- the row bound
  have hH : ∀ i, 1 + sN G x i = 1 + x (i - 1) + x i + x (i + 1) := fun i => by
    rw [sN_cycle hG]; ring
  have hab : ∀ i, ρ i ≤ x i := fun i => by
    rw [← hρ i]; nlinarith [hρ0 i, hρ0 (i - 1)]
  have hcd : ∀ i, η i ≤ x i := fun i => by
    rw [← hη i]; nlinarith [hη0 i, hη0 (i + 1)]
  have hrow : ∀ i, 0 < x i → (1 + r) * (A i + B i) ≤ (1 - r) * (1 + sN G x i) ^ 2 ∧
      (0 < x (i - 1) → 0 < x (i + 1) →
        (1 + r) * (A i + B i) < (1 - r) * (1 + sN G x i) ^ 2) := by
    intro i hi
    rw [hH i]
    rcases hr0.eq_or_lt with h0 | h0
    · have h := row_path (hρ0 (i - 1)) (hη0 (i + 1)) (hx i) (hab (i - 1)) (hcd (i + 1))
      rw [← h0]
      simp only [add_zero, sub_zero, one_mul]
      exact ⟨h.1, fun h1 h2 => h.2 (hρpos _ h1) (hηpos _ h2)⟩
    · have hθp : ∀ k, 0 < θ k := fun k => lt_of_le_of_ne (hθ0 k) fun h =>
        h0.ne' (prod_eq_zero (mem_univ k) h.symm)
      have hηp : ∀ k, 0 < η k := fun k => lt_of_le_of_ne (hη0 k) fun h => by
        have := hθp (k - 1)
        simp only [hθ, sub_add_cancel, ← h, zero_div, lt_irrefl] at this
      have hxp : ∀ k, 0 < x k := fun k => by rw [← hη k]; exact mul_pos (hηp k) (hη1 _)
      have hstrict : (1 + r) * (A i + B i) < (1 - r) * (1 + x (i - 1) + x i + x (i + 1)) ^ 2 := by
        set b := ρ (i - 1) with hb
        set c := η (i + 1) with hc
        set s := x i with hs
        have hb1 : 0 < 1 + b := by linarith [hρ0 (i - 1)]
        have hc1 : 0 < 1 + c := hη1 _
        set D := (1 + b) * (1 + c) + s with hD
        have hDi : (1 + ρ i + c) * (1 + b) = D := by
          have := hρ i; rw [hD]; linear_combination this
        have hDj : (1 + b + η i) * (1 + c) = D := by
          have := hη i; rw [hD]; linear_combination this
        have hD0 : 0 < D := by positivity
        have ei : D * p i = s := by
          have := (hDe i).ne'
          have h1 := hρ i
          simp only [hpd]
          rw [← hDi, ← hc, mul_div_assoc', div_eq_iff (by rw [hc]; exact this)]
          linear_combination (1 + ρ i + c) * h1
        have ej : D * p (i - 1) = b * (1 + c) := by
          have h1 : p (i - 1) = b / (1 + b + η i) := by
            simp only [hpd]; rw [sub_add_cancel]
          have : 0 < 1 + b + η i := by linarith [hη0 i]
          rw [h1, ← hDj]; field_simp
        have ek : D * p (i + 1) = c * (1 + b) := by
          have h2 : D * p i = s := ei
          have h3 : θ i * (1 + c) = c := div_mul_cancel₀ c hc1.ne'
          have h4 : (1 + c) * (D * p (i + 1)) = (1 + c) * (c * (1 + b)) := by
            rw [hp i]
            calc (1 + c) * (D * (θ i * (1 - p i))) = (θ i * (1 + c)) * (D - D * p i) := by ring
              _ = c * (D - s) := by rw [h3, h2]
              _ = (1 + c) * (c * (1 + b)) := by rw [hD]; ring
          exact mul_left_cancel₀ hc1.ne' h4
        have hy := L_ind θ heven hθ0 hθ1 hp
        rw [← hr] at hy
        have hyD : ∀ k t, D * p k = t → D * L θ (ind k) = t + r * (D - t) := by
          intro k t h; rw [hy k, ← h]; ring
        have hpull : ∀ {j k : Fin (M + 3 + 1)}, j ≠ k → nb G i = {j, i, k} → i ≠ j → i ≠ k →
            L θ (fun I => ind j I * ind k I) ≤
              x j * (L θ (ind k) - L θ (fun I => ind j I * ind k I)) ∧
            s * (1 + r - L θ (ind j) - L θ (ind k) + L θ (fun I => ind j I * ind k I)) =
              (1 + s) * L θ (ind i) := by
          intro j k h1 h2 h3 h4
          have h := removal hx i j k h1 h2 h3 h4
          simp only [hS] at h
          rw [hL1] at h
          constructor
          · apply le_of_mul_le_mul_left _ hC0
            linarith [h.1]
          · apply mul_left_cancel₀ hC0.ne'
            linarith [h.2]
        have n1 : nb G i = {i - 1, i, i + 1} := nb_cycle hG i
        have n2 : nb G i = {i + 1, i, i - 1} := by
          rw [n1]; ext u; simp only [mem_insert, mem_singleton]; tauto
        have h1 := hpull (pred_ne_succ i) n1 (ne_pred i).symm (ne_succ i)
        have h2 := hpull (pred_ne_succ i).symm n2 (ne_succ i) (ne_pred i).symm
        have k1 := removal_algebra (r := r) (hρ0 (i - 1)) (hη0 (i + 1)) hi hD
          (hyD i _ ei) (hyD (i - 1) _ ej) (hyD (i + 1) _ ek) h1.1 h1.2
        have hD2 : D = (1 + c) * (1 + b) + s := by rw [hD]; ring
        have k2 := removal_algebra (r := r) (hη0 (i + 1)) (hρ0 (i - 1)) hi hD2
          (hyD i _ ei) (hyD (i + 1) _ ek) (hyD (i - 1) _ ej) h2.1 h2.2
        rw [mul_comm (1 + η (i + 1)) (1 + ρ (i - 1))] at k2
        exact row_cycle (hρpos _ (hxp _)) (hηp _) hi h0 hr1 k1 k2 (hab _) (hcd _)
      exact ⟨hstrict.le, fun _ _ => hstrict⟩
  have h1r : 0 < 1 + r := by linarith
  have h1r' : 0 < 1 - r := by linarith
  have hHp : ∀ i, 0 < (1 + sN G x i) ^ 2 := fun i => by
    have := sN_nonneg (G := G) hx i; positivity
  -- one term of the comparison
  set g : Fin (M + 3 + 1) → ℝ := fun i =>
    (1 - r) / (1 + r) * q i - x i * w i ^ 2 / (1 + sN G x i) ^ 2 with hg
  have hgr : ∀ i, g i * ((1 + r) * (1 + sN G x i) ^ 2) =
      (1 - r) * (1 + sN G x i) ^ 2 * q i - (1 + r) * (x i * w i ^ 2) := by
    intro i
    have := (hHp i).ne'
    have h0 : 1 + sN G x i ≠ 0 := fun h => this (by rw [h]; ring)
    simp only [hg]; field_simp
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    refine le_of_mul_le_mul_right ?_ (mul_pos h1r (hHp i))
    rw [zero_mul, hgr]
    rcases (hx i).eq_or_lt with h | h
    · rw [← h]
      have := mul_nonneg (mul_nonneg h1r'.le (hHp i).le) (hq0 i)
      linarith
    · have h1 := mul_le_mul_of_nonneg_right (hrow i h).1 (hq0 i)
      have h2 := mul_le_mul_of_nonneg_left (hcs i) h1r.le
      linarith
  have htot : ∑ i, g i ≤ gw G w x := by
    simp only [hg, sum_sub_distrib, ← mul_sum]
    unfold gw vbw
    have : (1 - r) / (1 + r) * ∑ i, q i ≤ varf (wscore w) G x := by
      refine le_trans ?_ hvar
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ h1r'.le
      exact div_le_div_of_nonneg_right hsum h1r.le
    linarith
  refine ⟨(sum_nonneg fun i _ => hg0 i).trans htot, fun h0 i h1 h2 h3 => ?_⟩
  have hz : ∀ i, g i = 0 := by
    have h : ∑ i, g i = 0 := le_antisymm (h0 ▸ htot) (sum_nonneg fun i _ => hg0 i)
    intro i
    exact (sum_eq_zero_iff_of_nonneg fun i _ => hg0 i).1 h i (mem_univ i)
  have hθpos : ∀ i, 0 < x (i + 1) → 0 < θ i := fun i h => div_pos (hηpos _ h) (hη1 _)
  -- inner vertices
  have inner : ∀ i, 0 < x (i - 1) → 0 < x i → 0 < x (i + 1) → W i = 0 ∧ W (i + 1) = 0 := by
    intro i h1 h2 h3
    have hqz : q i = 0 := by
      by_contra hne
      have hqp : 0 < q i := lt_of_le_of_ne (hq0 i) (Ne.symm hne)
      have e := hgr i
      rw [hz i, zero_mul] at e
      have k1 := mul_lt_mul_of_pos_right ((hrow i h2).2 h1 h3) hqp
      have k2 := mul_le_mul_of_nonneg_left (hcs i) h1r.le
      linarith
    have hBp := hBpos i (hηpos _ h3)
    have a1 : 0 < x i / A i := div_pos h2 (hA0 i)
    have a2 : 0 < x i * θ i ^ 2 / B i :=
      div_pos (mul_pos h2 (pow_pos (hθpos i h3) 2)) hBp
    simp only [hq] at hqz
    have b1 := mul_nonneg a1.le (sq_nonneg (W i))
    have b2 := mul_nonneg a2.le (sq_nonneg (W (i + 1)))
    constructor
    · have : x i / A i * W i ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left a1.ne')
    · have : x i * θ i ^ 2 / B i * W (i + 1) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left a2.ne')
  obtain ⟨w1, w2⟩ := inner i h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · -- the left neighbor
    have e1 := hW (i - 1)
    rw [sub_add_cancel, w1, mul_zero, add_zero] at e1
    rw [← e1]
    by_contra hne
    have hWp : 0 < W (i - 1) ^ 2 := by positivity
    have e := hgr (i - 1)
    rw [hz, zero_mul, ← e1] at e
    simp only [hq, sub_add_cancel, w1] at e
    have hBp : 0 < B (i - 1) := hBpos (i - 1) (by rw [sub_add_cancel]; exact hηpos _ h2)
    have k := (hrow (i - 1) h1).1
    have k1 : (1 + r) * A (i - 1) < (1 - r) * (1 + sN G x (i - 1)) ^ 2 := by
      have := mul_pos h1r hBp; linarith
    have hAp := hA0 (i - 1)
    have k2 := mul_lt_mul_of_pos_right k1 (mul_pos (div_pos h1 hAp) hWp)
    have k3 : (1 + r) * A (i - 1) * (x (i - 1) / A (i - 1) * W (i - 1) ^ 2) =
        (1 + r) * (x (i - 1) * W (i - 1) ^ 2) := by field_simp
    rw [k3] at k2
    linarith
  · rw [← hW i, w1, w2]; ring
  · rw [← hW (i + 1), w2]
    rcases (hx (i + 1 + 1)).eq_or_lt with h | h
    · have : η (i + 1 + 1) = 0 := by
        have := hη (i + 1 + 1)
        rw [← h] at this
        exact (mul_eq_zero.1 this).resolve_right (hη1 _).ne'
      simp only [hθ, this]; ring
    · have := (inner (i + 1) (by rw [add_sub_cancel_right]; exact h2) h3 h).2
      rw [this]; ring

end Cyc
end DaviesKangOccupancy
