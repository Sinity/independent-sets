import IndependentSets.Proof.PathBounds

/- Uses the MIT-licensed DaviesKangOccupancy modules of Cinna Davis and OpenAI
Codex (see LICENSE.upstream). The centered moment calculation adapts
the expansion in Variance.lean. S_addEdge incorporates S_two_insert. -/
open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]

-- Expand (|I| - m)² - v with m and v held fixed across all three changes of law.
private theorem VLossProof_center (G : SimpleGraph V) (x : V → ℝ)
    (hx : ∀ i, 0 < x i) (m v : ℝ) :
    S G x (fun _ => True) (fun I =>
      (I.card : ℝ)^2 - 2*m*(I.card : ℝ) + (m^2-v)*1) =
      Z G x * (var G x - v + (occ G x - m)^2) := by
  have hz : Z G x ≠ 0 := (Z_pos (G := G) (fun i => (hx i).le)).ne'
  rw [S_add, S_sub, S_const_mul, S_const_mul, ← Y2, ← Y, ← Z, var, occ]
  field_simp
  ring

private theorem VLossProof_expand {G : SimpleGraph V} (x : V → ℝ)
    {i j k : V} (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k)
    (hne : i ≠ k) (a b t : ℝ) (f : Finset V → ℝ) :
    S G (vshift x (vdir i j k a b) t) (fun _ => True) f =
    S G x (fun _ => True) f +
      t * (a * Ev G x i f - Ev G x j f + b * Ev G x k f) +
      t^2 * a * b * Eik G x i k f := by
  rw [S_path_perturb G x _ f hij hjk hik hne
    (fun u hi hj hk => by simp [vshift, vdir, hi, hj, hk])]
  have h₁ := G.ne_of_adj hij
  have h₂ := G.ne_of_adj hjk
  simp [vshift, vdir, h₁, h₁.symm, h₂, h₂.symm, hne, hne.symm]
  ring

private theorem VLossProof_mass {G : SimpleGraph V} {x : V → ℝ}
    {i j k : V} {a b t : ℝ} (hx : ∀ v, 0 < x v)
    (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k) (hne : i ≠ k)
    (ha : 0 < a) (hb : 0 < b)
    (hv : a * vac G x i - vac G x j + b * vac G x k = 0) :
    Z G (vshift x (vdir i j k a b) (-t)) = Z G (vshift x (vdir i j k a b) t) ∧
    Z (addEdge G i k) x ≤ Z G (vshift x (vdir i j k a b) t) := by
  have hx' := fun v => (hx v).le
  have hz := Z_pos (G := G) hx'
  unfold vac at hv
  have hv' : a * Zv G x i - Zv G x j + b * Zv G x k = 0 := by
    field_simp at hv
    linarith only [hv]
  let one : Finset V → ℝ := fun _ => 1
  have he : 0 ≤ Eik G x i k one := S_nonneg hx' (fun _ _ _ => zero_le_one)
  have hp (s : ℝ) : Z G (vshift x (vdir i j k a b) s) =
      Z G x + s^2*a*b*Eik G x i k one := by
    have e := VLossProof_expand x hij hjk hik hne a b s one
    change Z G _ = Z G x + s * (a * Zv G x i - Zv G x j + b * Zv G x k) + _ at e
    rw [hv', mul_zero, add_zero] at e
    exact e
  rw [hp, hp, neg_sq]
  refine ⟨rfl, ?_⟩
  have h := S_addEdge G x one hik hne
  change Z (addEdge G i k) x = Z G x - x i * x k * Eik G x i k one at h
  rw [h]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (hx' i) (hx' k)) he)).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) ha.le) hb.le) he))

-- W is the common shifted mass, R the mass after inserting the edge.
private theorem VLossProof_balance {W R p q L A B C v d e g : ℝ}
    (hw : 0 < W) (hr : 0 < R) (hrw : R ≤ W) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : 0 ≤ L) (hc : v - C ≤ L)
    (h : p * (W * (A - v + d^2) + W * (B - v + e^2)) =
      -q * (R * (C - v + g^2))) :
    p * (A + B - 2*v) ≤ q * L := by
  apply le_of_mul_le_mul_left _ hw
  have h₁ := mul_nonneg (mul_nonneg hp hw.le) (add_nonneg (sq_nonneg d) (sq_nonneg e))
  have h₂ := mul_le_mul_of_nonneg_left (show v - C - g^2 ≤ L from
    (sub_le_self _ (sq_nonneg g)).trans hc) (mul_nonneg hq hr.le)
  have h₃ := mul_le_mul_of_nonneg_left hrw (mul_nonneg hq hl)
  linarith only [h, h₁, h₂, h₃]

theorem vt_loss : VLoss.{u} := by
  intro V inst G x i j k a b t hx hij hjk hik hne ha hb _ _ hpos hneg hv L hL hbound
  let f : Finset V → ℝ := fun I =>
    (I.card : ℝ)^2 - 2*occ G x*(I.card : ℝ) + ((occ G x)^2-var G x)*1
  have base : S G x (fun _ => True) f = 0 := by
    simpa [f] using VLossProof_center G x hx (occ G x) (var G x)
  have sum : x i * x k * (S G (vshift x (vdir i j k a b) t) (fun _ => True) f +
      S G (vshift x (vdir i j k a b) (-t)) (fun _ => True) f) =
      -(2*t^2*a*b) * S (addEdge G i k) x (fun _ => True) f := by
    rw [VLossProof_expand x hij hjk hik hne a b t f,
        VLossProof_expand x hij hjk hik hne a b (-t) f, S_addEdge G x f hik hne, base]
    ring
  obtain ⟨heq, hle⟩ := VLossProof_mass (t := t) hx hij hjk hik hne ha hb hv
  unfold f at sum
  rw [VLossProof_center G _ hpos, VLossProof_center G _ hneg,
    VLossProof_center (addEdge G i k) x hx, heq] at sum
  exact VLossProof_balance (Z_pos (fun v => (hpos v).le))
    (Z_pos (fun v => (hx v).le)) hle (mul_pos (hx i) (hx k)).le
    (by positivity) hL.le hbound sum

end DaviesKangOccupancy
