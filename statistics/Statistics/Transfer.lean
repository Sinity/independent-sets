import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Transfer matrices on a cycle

* `cyc_trace`: a cyclic product of `2 × 2` kernels whose row sums are constant.
* `exists_message`: the recursion `ρ i * (1 + ρ (σ i)) = x i` has a nonnegative solution.
* `recursion_unique`, `exists_recursion`: linear recursions with factors in `(-1, 1)`.
-/

open Finset
noncomputable section
namespace DaviesKangOccupancy
namespace Cyc

/-! ### the trace -/

/-- indicator of `true`. -/
def ib (a : Bool) : ℝ := if a then 1 else 0

/-- sum over the states of the vertices `1, …, N`, starting from the state `a` of vertex `0`. -/
def Q (N : ℕ) (K : Fin N → Bool → Bool → ℝ) (g : Bool → ℝ) (a : Bool) : ℝ :=
  ∑ s : Fin N → Bool, (∏ i : Fin N, K i ((Fin.cons a s : Fin (N + 1) → Bool) i.castSucc) (s i)) *
    g ((Fin.cons a s : Fin (N + 1) → Bool) (Fin.last N))

theorem Q_succ (N : ℕ) (K : Fin (N + 1) → Bool → Bool → ℝ) (g : Bool → ℝ) (a : Bool) :
    Q (N + 1) K g a = ∑ b, K 0 a b * Q N (fun i => K i.succ) g b := by
  unfold Q
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Fin.prod_univ_succ]
  have h1 : (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)) (b, s) = Fin.cons b s := rfl
  rw [h1]
  have h2 : (Fin.cons a (Fin.cons b s : Fin (N + 1) → Bool) : Fin (N + 2) → Bool)
      (Fin.last (N + 1)) = (Fin.cons b s : Fin (N + 1) → Bool) (Fin.last N) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  rw [h2]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]
  ring

/-- Kernels with constant row sums act triangularly on `1` and the indicator. -/
theorem Q_triangular (N : ℕ) : ∀ (K : Fin N → Bool → Bool → ℝ) (α β c : Fin N → ℝ),
    (∀ i a, K i a false + K i a true = α i) → (∀ i a, K i a true = c i + β i * ib a) →
    ∃ C : ℝ, ∀ (u v : ℝ) (a : Bool), Q N K (fun b => u + v * ib b) a =
      (∏ i, α i) * u + v * (C + (∏ i, β i) * ib a) := by
  induction N with
  | zero =>
    intro K α β c _ _
    refine ⟨0, fun u v a => ?_⟩
    simp [Q]
  | succ N ih =>
    intro K α β c h1 h2
    obtain ⟨C, hC⟩ := ih (fun i => K i.succ) (fun i => α i.succ) (fun i => β i.succ)
      (fun i => c i.succ) (fun i a => h1 _ a) (fun i a => h2 _ a)
    refine ⟨α 0 * C + (∏ i : Fin N, β i.succ) * c 0, fun u v a => ?_⟩
    rw [Q_succ, Fintype.sum_bool, hC, hC, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have e1 := h1 0 a
    have e2 := h2 0 a
    have e3 : K 0 a false = α 0 - (c 0 + β 0 * ib a) := by linarith
    rw [e3, e2]
    simp only [ib, ite_true, Bool.false_eq_true, ite_false]
    ring

theorem cyc_trace (N : ℕ) (K : Fin (N + 1) → Bool → Bool → ℝ) (α β c : Fin (N + 1) → ℝ)
    (h1 : ∀ i a, K i a false + K i a true = α i) (h2 : ∀ i a, K i a true = c i + β i * ib a) :
    ∑ s : Fin (N + 1) → Bool, ∏ i, K i (s i) (s (i + 1)) = (∏ i, α i) + ∏ i, β i := by
  have step : ∑ s : Fin (N + 1) → Bool, ∏ i, K i (s i) (s (i + 1)) =
      ∑ a, Q N (fun i => K i.castSucc) (fun b => K (Fin.last N) b a) a := by
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    unfold Q
    apply sum_congr rfl
    intro s _
    have h : (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)) (a, s) = Fin.cons a s := rfl
    rw [h, Fin.prod_univ_castSucc]
    simp only [Fin.last_add_one, Fin.coeSucc_eq_succ, Fin.cons_succ, Fin.cons_zero]
  obtain ⟨C, hC⟩ := Q_triangular N (fun i => K i.castSucc) (fun i => α i.castSucc)
    (fun i => β i.castSucc) (fun i => c i.castSucc) (fun i a => h1 _ a) (fun i a => h2 _ a)
  rw [step, Fintype.sum_bool]
  have e1 : (fun b => K (Fin.last N) b true) =
      fun b => c (Fin.last N) + β (Fin.last N) * ib b := by
    funext b; exact h2 _ b
  have e2 : (fun b => K (Fin.last N) b false) =
      fun b => (α (Fin.last N) - c (Fin.last N)) + (-β (Fin.last N)) * ib b := by
    funext b; have := h1 (Fin.last N) b; have := h2 (Fin.last N) b; linarith
  rw [e1, e2, hC, hC, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [ib, ite_true, Bool.false_eq_true, ite_false]
  ring

/-! ### recursions -/

variable {ι : Type*} [Fintype ι]

theorem recursion_unique (σ : ι → ι) (θ y : ι → ℝ) (hθ : ∀ i, |θ i| < 1)
    (hy : ∀ i, y i = θ i * y (σ i)) : ∀ i, y i = 0 := by
  intro i
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun i => |y i|) ⟨i, mem_univ i⟩
  have h1 : |y m| = |θ m| * |y (σ m)| := by rw [← abs_mul, ← hy m]
  have h2 := hm (σ m) (mem_univ _)
  have h3 : |y m| = 0 := by
    by_contra h
    have hpos : 0 < |y m| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
    have : |θ m| * |y (σ m)| ≤ |θ m| * |y m| := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith [hθ m]
  have h4 := hm i (mem_univ _)
  simp only [h3] at h4
  exact abs_nonpos_iff.1 h4

theorem exists_recursion (σ : ι → ι) (θ w : ι → ℝ) (hθ : ∀ i, |θ i| < 1) :
    ∃ W : ι → ℝ, ∀ i, W i + θ i * W (σ i) = w i := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun W i => W i + θ i * W (σ i)
      map_add' := by intro a b; funext i; simp only [Pi.add_apply]; ring
      map_smul' := by intro a b; funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro W hW
    funext i
    refine recursion_unique σ (fun i => -θ i) W (fun i => by rw [abs_neg]; exact hθ i) ?_ i
    intro i
    have : W i + θ i * W (σ i) = 0 := congrFun hW i
    linarith
  obtain ⟨W, hW⟩ := LinearMap.injective_iff_surjective.1 hinj w
  exact ⟨W, fun i => congrFun hW i⟩

/-- `log (1 + x e^{-u})` is a contraction in `u ≥ 0`. -/
theorem log_step {x X a b : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ Real.log (1 + x * Real.exp (-a)) - Real.log (1 + x * Real.exp (-b)) ∧
    Real.log (1 + x * Real.exp (-a)) - Real.log (1 + x * Real.exp (-b)) ≤
      X / (1 + X) * (b - a) := by
  have hb := Real.exp_pos (-b)
  have ha' := Real.exp_pos (-a)
  have hp : 0 < 1 + x * Real.exp (-a) := by positivity
  have hq : 0 < 1 + x * Real.exp (-b) := by positivity
  constructor
  · rw [sub_nonneg]
    apply Real.log_le_log hq
    have : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
    nlinarith
  · set q := x * Real.exp (-a) with hqd
    have hq0 : 0 ≤ q := by positivity
    have hqX : q ≤ X := by
      have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    -- weighted convexity of the exponential
    have hc := convexOn_exp.2 (Set.mem_univ (-(b - a))) (Set.mem_univ (0 : ℝ))
      (show 0 ≤ q / (1 + q) by positivity) (show 0 ≤ 1 / (1 + q) by positivity)
      (by field_simp; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
    have he : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hr : q / (1 + q) * Real.exp (-(b - a)) + 1 / (1 + q) =
        (1 + x * Real.exp (-b)) / (1 + q) := by
      rw [he, hqd]; field_simp; ring
    rw [hr] at hc
    have hl := Real.log_le_log (Real.exp_pos _) hc
    rw [Real.log_exp, Real.log_div hq.ne' hp.ne'] at hl
    have hk : q / (1 + q) ≤ X / (1 + X) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have := mul_le_mul_of_nonneg_right hk (sub_nonneg.2 hab)
    linarith

/-- The recursion for the messages has a nonnegative solution. -/
theorem exists_message (σ : ι → ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ ρ : ι → ℝ, (∀ i, 0 ≤ ρ i) ∧ ∀ i, ρ i * (1 + ρ (σ i)) = x i := by
  set X := ∑ i, x i with hXd
  have hX : 0 ≤ X := sum_nonneg fun i _ => hx i
  have hxX : ∀ i, x i ≤ X := fun i => single_le_sum (fun j _ => hx j) (mem_univ i)
  let Φ : (ι → ℝ) → (ι → ℝ) := fun u i => Real.log (1 + x i * Real.exp (-|u (σ i)|))
  have hκ : 0 ≤ X / (1 + X) := by positivity
  let κ : NNReal := ⟨X / (1 + X), hκ⟩
  have hc : ContractingWith κ Φ := by
    constructor
    · rw [← NNReal.coe_lt_coe]
      change X / (1 + X) < 1
      rw [div_lt_one (by linarith)]; linarith
    · apply LipschitzWith.of_dist_le_mul
      intro u v
      refine (dist_pi_le_iff (mul_nonneg κ.2 dist_nonneg)).2 ?_
      intro i
      have h1 : |(|u (σ i)| - |v (σ i)|)| ≤ dist u v :=
        (abs_abs_sub_abs_le _ _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist u v (σ i))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 κ.2)
      change dist (Real.log _) (Real.log _) ≤ X / (1 + X) * _
      rw [Real.dist_eq]
      rcases le_total |u (σ i)| |v (σ i)| with h | h
      · have := log_step (hx i) (hxX i) (abs_nonneg _) h
        rw [abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
        exact this.2
      · have := log_step (hx i) (hxX i) (abs_nonneg _) h
        rw [abs_sub_comm, abs_of_nonneg this.1, abs_of_nonneg (sub_nonneg.2 h)]
        exact this.2
  set u := hc.fixedPoint Φ with hud
  have hu : Φ u = u := hc.fixedPoint_isFixedPt
  have hui : ∀ i, u i = Real.log (1 + x i * Real.exp (-|u (σ i)|)) := fun i => (congrFun hu i).symm
  have hpos : ∀ i, 0 < 1 + x i * Real.exp (-|u (σ i)|) := fun i => by
    have := mul_nonneg (hx i) (Real.exp_pos (-|u (σ i)|)).le; linarith
  have hu0 : ∀ i, 0 ≤ u i := fun i => by
    rw [hui]; apply Real.log_nonneg
    have := mul_nonneg (hx i) (Real.exp_pos (-|u (σ i)|)).le; linarith
  have he : ∀ i, Real.exp (u i) - 1 = x i * Real.exp (-u (σ i)) := by
    intro i
    conv_lhs => rw [hui i]
    rw [Real.exp_log (hpos i), abs_of_nonneg (hu0 _)]; ring
  refine ⟨fun i => Real.exp (u i) - 1, fun i => ?_, fun i => ?_⟩
  · have := Real.one_le_exp (hu0 i); linarith
  · simp only [he i, add_sub_cancel]
    rw [mul_assoc, ← Real.exp_add]; simp

end Cyc
end DaviesKangOccupancy
