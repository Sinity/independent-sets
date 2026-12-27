import IndependentSets.Variance
import IndependentSets.MaxDegree
import IndependentSets.Ray

/-!
# Variance of the size of a hard-core random independent set

Statement file for the paper *A degree-sequence lower bound for hard-core variance*.
`G` is a finite simple graph and `x v ≥ 0` are vertex activities. An independent set `I`,
possibly empty, has probability proportional to `∏ i ∈ I, x i`.

| Paper | Declaration |
| --- | --- |
| Theorem 1 | `variance_lower_bound`, `variance_eq_iff` |
| Corollary 2 | `variance_degree_lower_bound`, `variance_degree_eq_iff` |
| Corollary 6 | `variance_fraction_maxDegree` |
| Corollary 7 and formula (10) | `gap_hasDerivAt`, `gap_strictMono`, `mean_lower_bound`, `mean_eq_iff`, `log_partition_lower_bound`, `log_partition_eq_iff` and the forms with `degree` |
| Proposition 9 | `variance_score_lower_bound`, `variance_marginal_lower_bound` |

The proofs rest on `DaviesKangOccupancy.variance_positive` (new) and, through it, on
`DaviesKangOccupancy.squares_comparison` and `DaviesKangOccupancy.var_lower`
(OpenAI Codex and Cinna Davis, MIT license).
-/

open Finset
open scoped Classical
open DaviesKangOccupancy

noncomputable section
namespace HardCore
universe u
variable {V : Type u} [Fintype V]

/-! ### Definitions -/

/-- All independent sets, including the empty set. -/
def independentSets (G : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun I => G.IsIndepSet (I : Set V)

/-- The partition function, the total weight of all independent sets. -/
def partitionFunction (G : SimpleGraph V) (x : V → ℝ) : ℝ :=
  ∑ I ∈ independentSets G, ∏ i ∈ I, x i

/-- The probability of an independent set. -/
def prob (G : SimpleGraph V) (x : V → ℝ) (I : Finset V) : ℝ :=
  (∏ i ∈ I, x i) / partitionFunction G x

/-- Expectation under the hard-core law. -/
def expect (G : SimpleGraph V) (x : V → ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ I ∈ independentSets G, prob G x I * f I

/-- Expected size. -/
def meanSize (G : SimpleGraph V) (x : V → ℝ) : ℝ := expect G x fun I => (I.card : ℝ)

/-- Variance of the size, as the expected squared deviation from the mean. -/
def varianceSize (G : SimpleGraph V) (x : V → ℝ) : ℝ :=
  expect G x fun I => ((I.card : ℝ) - meanSize G x) ^ 2

/-- Sum of the activities on the closed neighborhood of `v`. -/
def closedSum (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ :=
  x v + ∑ u ∈ G.neighborFinset v, x u

/-- Every connected component is complete. -/
def IsCliqueUnion {W : Type u} (H : SimpleGraph W) : Prop :=
  ∀ u v, H.Reachable u v → u ≠ v → H.Adj u v

/-! ### Translation to the working definitions -/

variable (G : SimpleGraph V) (x : V → ℝ)

theorem S_eq (f : Finset V → ℝ) :
    S G x (fun _ => True) f = ∑ I ∈ independentSets G, (∏ i ∈ I, x i) * f I := by
  rw [S_def, independentSets, sum_filter]
  apply sum_congr rfl
  intro I _
  by_cases h : Indep G I <;> simp [h, (indep_iff_isIndepSet G I).symm, wt]

theorem partition_eq : partitionFunction G x = Z G x := by
  rw [Z, S_eq, partitionFunction]
  simp

theorem expect_eq (f : Finset V → ℝ) :
    expect G x f = S G x (fun _ => True) f / Z G x := by
  rw [S_eq, expect, sum_div]
  apply sum_congr rfl
  intro I _
  rw [prob, partition_eq]
  ring

theorem mean_eq : meanSize G x = occ G x := expect_eq G x _

theorem closedSum_eq (v : V) : closedSum G x v = sN G x v := by
  have : nb G v = insert v (G.neighborFinset v) := by
    ext u; simp [mem_nb, SimpleGraph.mem_neighborFinset]
  rw [closedSum, sN, this, sum_insert (by simp)]

variable {x}

/-- The probabilities are nonnegative and sum to one. -/
theorem prob_nonneg (hx : ∀ v, 0 ≤ x v) (I : Finset V) : 0 ≤ prob G x I := by
  rw [prob, partition_eq]
  exact div_nonneg (prod_nonneg fun i _ => hx i) (Z_pos hx).le

theorem sum_prob (hx : ∀ v, 0 ≤ x v) : ∑ I ∈ independentSets G, prob G x I = 1 := by
  have h := expect_eq G x (fun _ => 1)
  rw [← Z, div_self (Z_pos (G := G) hx).ne'] at h
  simpa [expect] using h

theorem centered_eq (f : Finset V → ℝ) (m : ℝ)
    (hm : S G x (fun _ => True) f = m * Z G x) :
    S G x (fun _ => True) (fun I => (f I - m) ^ 2) =
      S G x (fun _ => True) (fun I => f I ^ 2) - m ^ 2 * Z G x := by
  have pt : ∀ I : Finset V, (f I - m) ^ 2 = f I ^ 2 - 2 * m * f I + m ^ 2 * 1 := by
    intro I; ring
  rw [S_congr (fun _ _ => Iff.rfl) (fun I _ _ => pt I), S_add, S_sub, S_const_mul,
    S_const_mul, hm, ← Z]
  ring

theorem variance_eq (hx : ∀ v, 0 ≤ x v) : varianceSize G x = var G x := by
  have hz := (Z_pos (G := G) hx).ne'
  have hm : S G x (fun _ => True) (fun I => (I.card : ℝ)) = occ G x * Z G x := by
    rw [occ, div_mul_cancel₀ _ hz]; rfl
  rw [varianceSize, mean_eq, expect_eq, centered_eq G _ _ hm, var, ← Y2, occ]
  field_simp

theorem cliqueUnion_iff {W : Type u} (H : SimpleGraph W) : Cluster H ↔ IsCliqueUnion H := by
  constructor
  · intro hC u v ⟨p⟩
    induction p with
    | nil => intro h; exact (h rfl).elim
    | @cons u a v hadj p ih =>
      intro huv
      by_cases hav : a = v
      · subst hav; exact hadj
      · exact hC u a v hadj (ih hav) huv
  · intro h u v w huv hvw huw
    exact h u w (huv.reachable.trans hvw.reachable) huw

/-! ### Restriction to the vertices of positive activity -/

/-- Inclusion of the positive support. -/
def inc (x : V → ℝ) : {v | 0 < x v} ↪ V := Function.Embedding.subtype _

omit [Fintype V] in
theorem off_support (hx : ∀ v, 0 ≤ x v) : ∀ v, v ∉ Set.range (inc x) → x v = 0 := by
  intro v hv
  have : ¬ 0 < x v := fun h => hv ⟨⟨v, h⟩, rfl⟩
  exact le_antisymm (not_lt.1 this) (hx v)

omit [Fintype V] in
theorem inc_pos (w : {v | 0 < x v}) : 0 < (x ∘ inc x) w := w.2

theorem sum_support (hx : ∀ v, 0 ≤ x v) (g : ℝ → ℝ) :
    ∑ v, x v * g (sN G x v) =
      ∑ w, (x ∘ inc x) w * g (sN (G.comap (inc x)) (x ∘ inc x) w) := by
  have h0 := off_support hx
  have : ∑ v, x v * g (sN G x v) = ∑ v ∈ univ.map (inc x), x v * g (sN G x v) := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv
    rw [h0 v (fun ⟨w, hw⟩ => hv (hw ▸ mem_map_of_mem _ (mem_univ w))), zero_mul]
  rw [this, sum_map]
  apply sum_congr rfl
  intro w _
  rw [sN_transport G (inc x) x h0 w]
  rfl

/-! ### Theorem 1 and Corollary 2 -/

theorem vg_eq (hx : ∀ v, 0 ≤ x v) :
    vg G x = varianceSize G x - ∑ v, x v / (1 + closedSum G x v) ^ 2 := by
  rw [variance_eq G hx, vg, vb]
  simp only [closedSum_eq]

theorem gap_and_equality (hx : ∀ v, 0 ≤ x v) :
    0 ≤ vg G x ∧ (vg G x = 0 ↔ IsCliqueUnion (G.induce {v | 0 < x v})) := by
  rw [vt_transport G (inc x) x (off_support hx), ← cliqueUnion_iff]
  exact variance_positive (G.comap (inc x)) (x ∘ inc x) inc_pos

/-- **Theorem 1**, inequality. -/
theorem variance_lower_bound (hx : ∀ v, 0 ≤ x v) :
    ∑ v, x v / (1 + closedSum G x v) ^ 2 ≤ varianceSize G x := by
  have h := (gap_and_equality G hx).1
  rwa [vg_eq G hx, sub_nonneg] at h

/-- **Theorem 1**, equality. Vertices of activity zero play no role. -/
theorem variance_eq_iff (hx : ∀ v, 0 ≤ x v) :
    varianceSize G x = ∑ v, x v / (1 + closedSum G x v) ^ 2 ↔
      IsCliqueUnion (G.induce {v | 0 < x v}) := by
  have h := (gap_and_equality G hx).2
  rwa [vg_eq G hx, sub_eq_zero] at h

theorem closedSum_common (lam : ℝ) (v : V) :
    closedSum G (fun _ => lam) v = ((G.degree v : ℝ) + 1) * lam := by
  rw [closedSum, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

/-- **Corollary 2**, inequality. -/
theorem variance_degree_lower_bound {lam : ℝ} (hlam : 0 < lam) :
    ∑ v, lam / (1 + ((G.degree v : ℝ) + 1) * lam) ^ 2 ≤ varianceSize G (fun _ => lam) := by
  simpa only [closedSum_common] using variance_lower_bound G (fun _ => hlam.le)

/-- **Corollary 2**, equality. -/
theorem variance_degree_eq_iff {lam : ℝ} (hlam : 0 < lam) :
    varianceSize G (fun _ => lam) = ∑ v, lam / (1 + ((G.degree v : ℝ) + 1) * lam) ^ 2 ↔
      IsCliqueUnion G := by
  have h := (variance_positive G (fun _ => lam) (fun _ => hlam)).2
  rw [vg_eq G (fun _ => hlam.le), sub_eq_zero, cliqueUnion_iff] at h
  simpa only [closedSum_common] using h

/-! ### Corollary 6, the maximum degree (Zhang and Xu) -/

theorem S_common (lam : ℝ) (φ : ℕ → ℝ) :
    S G (fun _ => lam) (fun _ => True) (fun I => φ I.card) =
      ∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
        φ I.card * lam ^ I.card := by
  rw [S_eq, independentSets]
  apply sum_congr rfl
  intro I _
  rw [prod_const, mul_comm]

/-- **Corollary 6**. `varianceSize / n` is the variance fraction. -/
theorem variance_fraction_maxDegree [Nonempty V] {lam : ℝ} (hlam : 0 < lam) :
    lam / (1 + ((G.maxDegree : ℝ) + 1) * lam) ^ 2 ≤
        varianceSize G (fun _ => lam) / (Fintype.card V : ℝ) ∧
      (varianceSize G (fun _ => lam) / (Fintype.card V : ℝ) =
          lam / (1 + ((G.maxDegree : ℝ) + 1) * lam) ^ 2 ↔
        ∀ v, G.IsNClique (G.maxDegree + 1) (univ.filter (G.Reachable v))) := by
  have h := variance_maxDegree G hlam
  have e : varianceSize G (fun _ => lam) =
      (∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
          (I.card : ℝ) ^ 2 * lam ^ I.card) /
        (∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), lam ^ I.card) -
      ((∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
          (I.card : ℝ) * lam ^ I.card) /
        (∑ I ∈ univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), lam ^ I.card)) ^ 2 := by
    rw [variance_eq G (fun _ => hlam.le), var, Y2, Y, Z, S_common G lam (fun n => (n : ℝ) ^ 2),
      S_common G lam (fun n => (n : ℝ)), S_common G lam (fun _ => (1 : ℝ))]
    simp only [one_mul]
  rw [e]
  exact h

/-! ### Corollary 7, integration along rays -/

/-- The gap in the mean bound at activities `t * x`. -/
def meanGap (x : V → ℝ) (t : ℝ) : ℝ :=
  meanSize G (fun v => t * x v) - ∑ v, t * x v / (1 + closedSum G (fun w => t * x w) v)

theorem meanGap_eq : meanGap G x = rayGap G x := by
  funext t
  rw [meanGap, mean_eq, rayGap, bnd]
  simp only [closedSum_eq]

/-- The derivative of the mean gap is the variance gap divided by `t`. -/
theorem gap_hasDerivAt (hx : ∀ v, 0 ≤ x v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (meanGap G x)
      ((varianceSize G (fun v => t * x v) -
        ∑ v, t * x v / (1 + closedSum G (fun w => t * x w) v) ^ 2) / t) t := by
  rw [meanGap_eq, ← vg_eq G (fun v => mul_nonneg ht.le (hx v))]
  exact hasDerivAt_rayGap G x hx ht

/-- Outside unions of cliques the mean gap increases strictly from zero. -/
theorem gap_strictMono (hx : ∀ v, 0 < x v) (hG : ¬ IsCliqueUnion G) :
    StrictMonoOn (meanGap G x) (Set.Ici 0) := by
  rw [meanGap_eq]
  exact strictMonoOn_rayGap_nonneg G x hx (fun h => hG ((cliqueUnion_iff G).1 h))

theorem occ_pos_case (hx : ∀ v, 0 < x v) :
    bnd G x ≤ occ G x ∧ (occ G x = bnd G x ↔ Cluster G) := by
  by_cases hC : Cluster G
  · have h := cluster_occ_eq hC (fun v => (hx v).le)
    exact ⟨h.ge, fun _ => hC, fun _ => h⟩
  · have h := strictMonoOn_rayGap_nonneg G x hx hC (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 zero_le_one) zero_lt_one
    rw [rayGap_zero] at h
    simp only [rayGap, one_mul] at h
    have h' := sub_pos.1 h
    exact ⟨h'.le, fun e => (h'.ne' e).elim, fun c => (hC c).elim⟩

theorem mean_and_equality (hx : ∀ v, 0 ≤ x v) :
    ∑ v, x v / (1 + closedSum G x v) ≤ meanSize G x ∧
      (meanSize G x = ∑ v, x v / (1 + closedSum G x v) ↔
        IsCliqueUnion (G.induce {v | 0 < x v})) := by
  have h := occ_pos_case (G.comap (inc x)) (x := x ∘ inc x) inc_pos
  rw [← occ_transport G (inc x) x (off_support hx), ← bnd_transport G (inc x) x (off_support hx),
    cliqueUnion_iff] at h
  simp only [closedSum_eq, mean_eq]
  exact h

/-- **Corollary 7**, the mean (OpenAI Codex and Davis). -/
theorem mean_lower_bound (hx : ∀ v, 0 ≤ x v) :
    ∑ v, x v / (1 + closedSum G x v) ≤ meanSize G x := (mean_and_equality G hx).1

theorem mean_eq_iff (hx : ∀ v, 0 ≤ x v) :
    meanSize G x = ∑ v, x v / (1 + closedSum G x v) ↔
      IsCliqueUnion (G.induce {v | 0 < x v}) := (mean_and_equality G hx).2

/-- The gap in the logarithmic partition function bound along a ray. -/
def logGap (x : V → ℝ) (t : ℝ) : ℝ :=
  Real.log (Z G (fun v => t * x v)) - ∑ v, x v / sN G x v * Real.log (1 + t * sN G x v)

theorem hasDerivAt_logGap (hx : ∀ v, 0 < x v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (logGap G x) (rayGap G x t / t) t := by
  have hy : ∀ v, 0 ≤ t * x v := fun v => mul_nonneg ht.le (hx v).le
  have hZ := Z_pos (G := G) hy
  have h1 : HasDerivAt (fun s => Z G (fun v => s * x v)) (Y G (fun v => t * x v) / t) t := by
    have h := hasDerivAt_S_scale G (fun v => t * x v) (fun _ => True) (fun _ => (1 : ℝ))
    have hd : HasDerivAt (fun s : ℝ => s / t) (1 / t) t := (hasDerivAt_id t).div_const t
    have hc := h.comp_of_eq t hd (div_self ht.ne').symm
    have e : (fun s => S G (fun v => s * (t * x v)) (fun _ => True) (fun _ => (1 : ℝ))) ∘
        (fun s : ℝ => s / t) = fun s => Z G (fun v => s * x v) := by
      funext s
      simp only [Function.comp_apply, ← mul_assoc, div_mul_cancel₀ _ ht.ne']
      rfl
    have e2 : S G (fun v => t * x v) (fun _ => True) (fun I => (1 : ℝ) * I.card) =
        Y G (fun v => t * x v) := by
      rw [Y]; simp only [one_mul]
    rw [e, e2, mul_one_div] at hc
    exact hc
  have h2 : HasDerivAt (fun s => ∑ v, x v / sN G x v * Real.log (1 + s * sN G x v))
      (∑ v, x v / (1 + t * sN G x v)) t := by
    apply HasDerivAt.fun_sum
    intro v _
    have hs : 0 < sN G x v :=
      lt_of_lt_of_le (hx v) (single_le_sum (fun u _ => (hx u).le) (self_mem_nb G v))
    have hpos : 0 < 1 + t * sN G x v := by positivity
    have hl : HasDerivAt (fun s => 1 + s * sN G x v) (sN G x v) t := by
      simpa using ((hasDerivAt_id t).mul_const (sN G x v)).const_add 1
    have h := (hl.log hpos.ne').const_mul (x v / sN G x v)
    have e : x v / sN G x v * (sN G x v / (1 + t * sN G x v)) = x v / (1 + t * sN G x v) := by
      field_simp
    rwa [e] at h
  have h := (h1.log hZ.ne').sub h2
  have e : Y G (fun v => t * x v) / t / Z G (fun v => t * x v) -
      ∑ v, x v / (1 + t * sN G x v) = rayGap G x t / t := by
    rw [rayGap, occ, bnd, sub_div, sum_div]
    congr 1
    · field_simp
    · apply sum_congr rfl
      intro v _
      rw [sN_scale, mul_comm t (x v)]
      field_simp
  rwa [e] at h

theorem logGap_zero : logGap G x 0 = 0 := by
  have : Z G (fun v => 0 * x v) = 1 := by
    have h := S_scale G x (fun _ => True) (fun _ => (1 : ℝ)) 0
    rw [Z, h, sum_eq_single ∅]
    · simp [indep_empty, wt]
    · intro I _ hI
      rw [zero_pow (card_ne_zero.2 (ne_empty_iff_nonempty.1 hI)), mul_zero]
    · intro h; exact (h (mem_univ _)).elim
  rw [logGap, this]
  simp

theorem continuousOn_logGap (hx : ∀ v, 0 < x v) : ContinuousOn (logGap G x) (Set.Ici 0) := by
  have hy (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : ∀ v, 0 ≤ t * x v :=
    fun v => mul_nonneg ht (hx v).le
  have hZ : Continuous (fun t : ℝ => Z G (fun v => t * x v)) := by
    unfold Z S wt
    fun_prop
  refine ContinuousOn.sub
    (hZ.continuousOn.log (fun t ht => (Z_pos (G := G) (hy t ht)).ne')) ?_
  apply continuousOn_finsetSum
  intro v _
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.log
  · fun_prop
  · intro t ht
    have hs := sN_nonneg (G := G) (fun u => (hx u).le) v
    have := mul_nonneg (Set.mem_Ici.1 ht) hs
    positivity

theorem log_pos_case (hx : ∀ v, 0 < x v) :
    ∑ v, x v / sN G x v * Real.log (1 + sN G x v) ≤ Real.log (Z G x) ∧
      (Real.log (Z G x) = ∑ v, x v / sN G x v * Real.log (1 + sN G x v) ↔ Cluster G) := by
  have e1 : logGap G x 1 = Real.log (Z G x) -
      ∑ v, x v / sN G x v * Real.log (1 + sN G x v) := by simp only [logGap, one_mul]
  by_cases hC : Cluster G
  · have hd : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv (logGap G x) t = 0 := by
      intro t ht
      rw [interior_Ici] at ht
      have ht' : 0 < t := ht
      rw [(hasDerivAt_logGap G hx ht').deriv,
        rayGap_cluster G x (fun v => (hx v).le) hC ht'.le, zero_div]
    have hdiff : DifferentiableOn ℝ (logGap G x) (interior (Set.Ici 0)) := by
      intro t ht
      rw [interior_Ici] at ht
      exact (hasDerivAt_logGap G hx ht).differentiableAt.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_logGap G hx) hdiff
      (fun t ht => (hd t ht).ge)
    have ha := antitoneOn_of_deriv_nonpos (convex_Ici 0) (continuousOn_logGap G hx) hdiff
      (fun t ht => (hd t ht).le)
    have h0 : logGap G x 1 = 0 := by
      have a := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
      have b := ha (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
      rw [logGap_zero] at a b
      exact le_antisymm b a
    rw [e1, sub_eq_zero] at h0
    exact ⟨h0.ge, fun _ => hC, fun _ => h0⟩
  · have hs : StrictMonoOn (logGap G x) (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_logGap G hx)
      rw [interior_Ici]
      intro t ht
      have ht' : 0 < t := ht
      rw [(hasDerivAt_logGap G hx ht').deriv]
      have h := strictMonoOn_rayGap_nonneg G x hx hC (Set.mem_Ici.2 le_rfl)
        (Set.mem_Ici.2 ht'.le) ht'
      rw [rayGap_zero] at h
      exact div_pos h ht'
    have h := hs (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_lt_one
    rw [logGap_zero, e1] at h
    have h' := sub_pos.1 h
    exact ⟨h'.le, fun e => (h'.ne' e).elim, fun c => (hC c).elim⟩

theorem log_and_equality (hx : ∀ v, 0 ≤ x v) :
    ∑ v, x v / closedSum G x v * Real.log (1 + closedSum G x v) ≤
        Real.log (partitionFunction G x) ∧
      (Real.log (partitionFunction G x) =
          ∑ v, x v / closedSum G x v * Real.log (1 + closedSum G x v) ↔
        IsCliqueUnion (G.induce {v | 0 < x v})) := by
  have h := log_pos_case (G.comap (inc x)) (x := x ∘ inc x) inc_pos
  have hZ : Z G x = Z (G.comap (inc x)) (x ∘ inc x) :=
    S_card_transport G (inc x) x (off_support hx) (fun _ => (1 : ℝ))
  have hs := sum_support G hx (fun s => s⁻¹ * Real.log (1 + s))
  simp only [← mul_assoc, ← div_eq_mul_inv] at hs
  rw [← hZ, ← hs, cliqueUnion_iff] at h
  simp only [closedSum_eq, partition_eq]
  exact h

/-- **Corollary 7**, the partition function. A vertex of activity zero contributes zero. -/
theorem log_partition_lower_bound (hx : ∀ v, 0 ≤ x v) :
    ∑ v, x v / closedSum G x v * Real.log (1 + closedSum G x v) ≤
      Real.log (partitionFunction G x) := (log_and_equality G hx).1

theorem log_partition_eq_iff (hx : ∀ v, 0 ≤ x v) :
    Real.log (partitionFunction G x) =
        ∑ v, x v / closedSum G x v * Real.log (1 + closedSum G x v) ↔
      IsCliqueUnion (G.induce {v | 0 < x v}) := (log_and_equality G hx).2

/-- Common activity: Conjecture A of Davies and Kang (OpenAI Codex and Davis). -/
theorem mean_degree_lower_bound {lam : ℝ} (hlam : 0 < lam) :
    ∑ v, lam / (1 + ((G.degree v : ℝ) + 1) * lam) ≤ meanSize G (fun _ => lam) := by
  simpa only [closedSum_common] using mean_lower_bound G (fun _ => hlam.le)

/-- Common activity: the lower bound of Sah, Sawhney, Stoner and Zhao. -/
theorem log_partition_degree_lower_bound {lam : ℝ} (hlam : 0 < lam) :
    ∑ v, Real.log (1 + ((G.degree v : ℝ) + 1) * lam) / ((G.degree v : ℝ) + 1) ≤
      Real.log (partitionFunction G (fun _ => lam)) := by
  have h := log_partition_lower_bound G (x := fun _ => lam) (fun _ => hlam.le)
  simp only [closedSum_common] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro v _
  have : (0 : ℝ) < (G.degree v : ℝ) + 1 := by positivity
  field_simp

/-! ### Proposition 9, arbitrary vertex scores -/

/-- The score of a set. -/
def score (f : V → ℝ) (I : Finset V) : ℝ := ∑ i ∈ I, f i

/-- The probability that `v` is selected. -/
def marginal (x : V → ℝ) (v : V) : ℝ := expect G x fun I => if v ∈ I then 1 else 0

theorem S_ind_Yi (i j : V) :
    S G x (fun _ => True) (fun I => (if j ∈ I then (1 : ℝ) else 0) * Yi G x i I) =
      if j = i then x i * Zv G x i else 0 := by
  have e : S G x (fun _ => True) (fun I => (if j ∈ I then (1 : ℝ) else 0) * Yi G x i I) =
      S G x (fun I => j ∈ I ∧ i ∈ I) (fun _ => 1) -
        x i * S G x (fun I => j ∈ I ∧ Disjoint I (nb G i)) (fun _ => 1) := by
    simp only [S_def, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro I _
    simp only [Yi]
    by_cases h1 : Indep G I <;> by_cases h2 : j ∈ I <;> by_cases h3 : i ∈ I <;>
      by_cases h4 : Disjoint I (nb G i) <;> simp [h1, h2, h3, h4] <;> ring
  rw [e, S_mem_mem, S_mem_disj]
  by_cases h : j = i
  · subst h
    simp [self_mem_nb]
  · by_cases ha : G.Adj j i
    · have : j ∈ nb G i := mem_nb.2 (Or.inr ha.symm)
      simp [h, ha, this]
    · have : j ∉ nb G i := by
        rw [mem_nb]
        rintro (h' | h')
        · exact h h'
        · exact ha h'.symm
      simp [h, ha, this]
      ring

theorem S_score_Yi (f : V → ℝ) (i : V) :
    S G x (fun _ => True) (fun I => score f I * Yi G x i I) = f i * (x i * Zv G x i) := by
  have pt : ∀ I : Finset V, score f I * Yi G x i I =
      ∑ j, f j * ((if j ∈ I then (1 : ℝ) else 0) * Yi G x i I) := by
    intro I
    have e : score f I = ∑ j, f j * (if j ∈ I then (1 : ℝ) else 0) := by simp [score]
    rw [e, sum_mul]
    apply sum_congr rfl
    intro j _
    ring
  rw [S_congr (fun _ _ => Iff.rfl) (fun I _ _ => pt I), S_sum]
  simp_rw [S_const_mul, S_ind_Yi]
  simp

/-- The row sum of the covariance matrix of the residuals. -/
theorem Cm_row_le (hx : ∀ v, 0 ≤ x v) (i : V) :
    ∑ j, Cm G x i j ≤ x i * ((1 + sN G x i) * Zv G x i) := by
  have e : ∀ j, Cm G x i j = (if i = j then x i * (1 + x i) * Zv G x i else 0) +
      (if G.Adj i j then x i * x j * Zij G x i j else 0) := by
    intro j
    rw [Cm]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hz : ∀ j, Zij G x i j ≤ Zv G x i := fun j =>
    S_le_of_imp hx (fun _ _ h => h.1) (fun _ _ _ => zero_le_one)
  have hs : sN G x i = x i + ∑ j, (if G.Adj i j then x j else 0) := by
    rw [← closedSum_eq, closedSum, ← sum_filter]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext u; simp
  have h2 : ∑ j, (if G.Adj i j then x i * x j * Zij G x i j else 0) ≤
      ∑ j, x i * Zv G x i * (if G.Adj i j then x j else 0) := by
    apply sum_le_sum
    intro j _
    by_cases h : G.Adj i j
    · rw [ite_eq_left h, ite_eq_left h]
      calc x i * x j * Zij G x i j ≤ x i * x j * Zv G x i :=
            mul_le_mul_of_nonneg_left (hz j) (mul_nonneg (hx i) (hx j))
        _ = _ := by ring
    · simp [h]
  rw [sum_congr rfl (fun j _ => e j), sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ i), hs]
  rw [← mul_sum] at h2
  linarith [h2]

theorem Cm_nonneg (hx : ∀ v, 0 ≤ x v) (i j : V) : 0 ≤ Cm G x i j := by
  have h1 : 0 ≤ Zij G x i j := S_nonneg hx (fun _ _ _ => zero_le_one)
  have h2 : 0 ≤ Zv G x i := S_nonneg hx (fun _ _ _ => zero_le_one)
  have hi := hx i
  have hj := hx j
  rw [Cm]
  split_ifs <;> positivity

theorem Cm_comm (i j : V) : Cm G x i j = Cm G x j i := by
  rw [← S_Yi_Yi, ← S_Yi_Yi]
  exact S_congr (fun _ _ => Iff.rfl) (fun _ _ _ => mul_comm _ _)

/-- The quadratic form is at most its weighted diagonal. -/
theorem Cm_form_le (hx : ∀ v, 0 ≤ x v) (c : V → ℝ) :
    ∑ i, ∑ j, c i * c j * Cm G x i j ≤
      ∑ i, c i ^ 2 * (x i * ((1 + sN G x i) * Zv G x i)) := by
  have h1 : ∑ i, ∑ j, c i * c j * Cm G x i j ≤
      ∑ i, ∑ j, (c i ^ 2 / 2 * Cm G x i j + c j ^ 2 / 2 * Cm G x i j) := by
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    have := mul_le_mul_of_nonneg_right
      (show c i * c j ≤ c i ^ 2 / 2 + c j ^ 2 / 2 by nlinarith [sq_nonneg (c i - c j)])
      (Cm_nonneg G hx i j)
    linarith
  have h2 : ∑ i, ∑ j, c j ^ 2 / 2 * Cm G x i j = ∑ i, ∑ j, c i ^ 2 / 2 * Cm G x i j := by
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [Cm_comm]
  have h3 : ∑ i, ∑ j, (c i ^ 2 / 2 * Cm G x i j + c j ^ 2 / 2 * Cm G x i j) =
      ∑ i, c i ^ 2 * ∑ j, Cm G x i j := by
    simp_rw [sum_add_distrib]
    rw [h2, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [← mul_sum]; ring
  rw [h3] at h1
  exact h1.trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Cm_row_le G hx i) (sq_nonneg _))

theorem marginal_eq (v : V) : marginal G x v = x v * Zv G x v / Z G x := by
  rw [marginal, expect_eq, ← S_mem]
  congr 1
  simp only [S_def]
  apply sum_congr rfl
  intro I _
  by_cases h1 : Indep G I <;> by_cases h2 : v ∈ I <;> simp [h1, h2]

/-- Variance of a vertex score. -/
def varianceScore (G : SimpleGraph V) (x f : V → ℝ) : ℝ :=
  expect G x fun I => (score f I - expect G x (score f)) ^ 2

/-- **Proposition 9**. A variance bound for every real vertex score. -/
theorem variance_score_lower_bound (hx : ∀ v, 0 ≤ x v) (f : V → ℝ) :
    ∑ v, f v ^ 2 * marginal G x v / (1 + closedSum G x v) ≤ varianceScore G x f := by
  have hZ := Z_pos (G := G) hx
  set m := expect G x (score f) with hm
  set c : V → ℝ := fun i => f i / (1 + sN G x i) with hc
  have hs : ∀ i, 0 < 1 + sN G x i := fun i =>
    add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx i)
  have h0 : 0 ≤ S G x (fun _ => True) (fun I => (score f I - m - ∑ i, c i * Yi G x i I) ^ 2) :=
    S_nonneg hx (fun I _ _ => sq_nonneg _)
  have pt : ∀ I : Finset V, (score f I - m - ∑ i, c i * Yi G x i I) ^ 2 =
      (score f I - m) ^ 2 + ∑ i, (-(2 * c i)) * (score f I * Yi G x i I - m * Yi G x i I) +
        ∑ i, ∑ j, (c i * c j) * (Yi G x i I * Yi G x j I) := by
    intro I
    have a : (∑ i, c i * Yi G x i I) ^ 2 = ∑ i, ∑ j, (c i * c j) * (Yi G x i I * Yi G x j I) := by
      rw [sq, sum_mul_sum]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      ring
    have b : ∑ i, (-(2 * c i)) * (score f I * Yi G x i I - m * Yi G x i I) =
        -2 * (score f I - m) * ∑ i, c i * Yi G x i I := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [b, ← a]; ring
  rw [S_congr (fun _ _ => Iff.rfl) (fun I _ _ => pt I), S_add, S_add, S_sum, S_sum] at h0
  simp_rw [S_sum, S_const_mul, S_sub, S_const_mul, S_score_Yi, S_Yi, S_Yi_Yi] at h0
  have hq := Cm_form_le G hx c
  have e1 : ∑ i, c i ^ 2 * (x i * ((1 + sN G x i) * Zv G x i)) =
      ∑ i, f i ^ 2 * (x i * Zv G x i) / (1 + sN G x i) := by
    apply sum_congr rfl; intro i _
    have := (hs i).ne'
    simp only [hc]; field_simp
  have e2 : ∑ i, (-(2 * c i)) * (f i * (x i * Zv G x i) - m * 0) =
      -2 * ∑ i, f i ^ 2 * (x i * Zv G x i) / (1 + sN G x i) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _
    simp only [hc]; ring
  rw [e1] at hq
  rw [e2] at h0
  have key : ∑ i, f i ^ 2 * (x i * Zv G x i) / (1 + sN G x i) ≤
      S G x (fun _ => True) (fun I => (score f I - m) ^ 2) := by linarith
  rw [varianceScore, expect_eq, ← hm, le_div_iff₀ hZ, sum_mul]
  refine le_trans (le_of_eq ?_) key
  apply sum_congr rfl; intro i _
  rw [marginal_eq, closedSum_eq]
  field_simp

/-- **Proposition 9** for the size. -/
theorem variance_marginal_lower_bound (hx : ∀ v, 0 ≤ x v) :
    ∑ v, marginal G x v / (1 + closedSum G x v) ≤ varianceSize G x := by
  have h := variance_score_lower_bound G hx (fun _ => 1)
  have e : score (fun _ : V => (1 : ℝ)) = fun I : Finset V => (I.card : ℝ) := by
    funext I; simp [score]
  simp only [one_pow, one_mul] at h
  rwa [varianceScore, e] at h

end HardCore
