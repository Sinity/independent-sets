/-
Adapted from the Davies-Kang occupancy proofs by Cinna Davis and OpenAI Codex
(1337isnot1337/solved-conjectures at 7321bdbfad2d8114b73205d94ea99c337c31c0aa, MIT license,
see LICENSE.upstream in the repository root) and from this repository's variance proof.
-/
import IndependentSets.Proof.Benchmark
import Conjectures.DaviesKangOccupancy.Variance
import Conjectures.DaviesKangOccupancy.Squares

/-!
# Perturbation steps for a general statistic

The statistic `f` takes values in `ι → ℝ`. `Inc f e G` says that every legal insertion of `v`
moves `f` by at least one in the direction `e v`.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V] {ι : Type} [Fintype ι]

/-- mean of the coordinate `c` of the statistic. -/
def mf (f : Finset V → ι → ℝ) (G : SimpleGraph V) (x : V → ℝ) (c : ι) : ℝ :=
  S G x (fun _ => True) (fun I => f I c) / Z G x

/-- total variance `E|f - E f|²`. -/
def varf (f : Finset V → ι → ℝ) (G : SimpleGraph V) (x : V → ℝ) : ℝ :=
  ∑ c, (S G x (fun _ => True) (fun I => (f I c)^2) / Z G x - (mf f G x c)^2)

def vgf (f : Finset V → ι → ℝ) (G : SimpleGraph V) (x : V → ℝ) : ℝ := varf f G x - vb G x

/-- every legal insertion of `v` moves `f` by at least one in the direction `e v`. -/
def Inc (f : Finset V → ι → ℝ) (e : V → ι → ℝ) (G : SimpleGraph V) : Prop :=
  ∀ v J, v ∉ J → Indep G (insert v J) → 1 ≤ ∑ c, e v c * (f (insert v J) c - f J c)

/-! ### clique directions -/

namespace Stat

/-- At fixed numerator the reciprocal square has positive midpoint excess. -/
private theorem VCliqueProof_strict {x u d : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hp : 0 < u + d) (hm : 0 < u - d) (hd : d ≠ 0) :
    0 < x / (u + d)^2 + x / (u - d)^2 - 2 * (x / u^2) := by
  have e : x / (u + d)^2 + x / (u - d)^2 - 2 * (x / u^2) =
      2 * x * d^2 * (2 * u^2 + (u + d) * (u - d)) /
        (u^2 * (u + d)^2 * (u - d)^2) := by
    field_simp
    ring
  rw [e]
  positivity

section clique
variable {G : SimpleGraph V} {x h : V → ℝ}

private theorem VCliqueProof_bench (hx : ∀ v, 0 < x v) {t : ℝ} (ht : 0 < t)
    (hp : ∀ v, 0 < vshift x h t v) (hm : ∀ v, 0 < vshift x h (-t) v)
    (hterm : ∀ w, h w = 0 ∨ sN G h w = 0) (hex : ∃ w, h w = 0 ∧ sN G h w ≠ 0) :
    0 < vb G (vshift x h t) + vb G (vshift x h (-t)) - 2 * vb G x := by
  have strict (w : V) (hw : h w = 0) (hd : sN G h w ≠ 0) :
      0 < vshift x h t w / (1 + sN G (vshift x h t) w)^2 +
        vshift x h (-t) w / (1 + sN G (vshift x h (-t)) w)^2 -
        2 * (x w / (1 + sN G x w)^2) := by
    have hu := sN_nonneg (G := G) (fun v => (hx v).le) w
    have h1 := sN_nonneg (G := G) (x := vshift x h t) (fun v => (hp v).le) w
    have h2 := sN_nonneg (G := G) (x := vshift x h (-t)) (fun v => (hm v).le) w
    unfold vshift at h1 h2 ⊢
    rw [sN_lin] at h1 h2
    rw [sN_lin, sN_lin]
    rw [hw, mul_zero, mul_zero, add_zero, ← add_assoc, ← add_assoc, neg_mul, ← sub_eq_add_neg]
    exact VCliqueProof_strict (u := 1 + sN G x w) (d := t * sN G h w) (hx w)
      (by linarith only [hu]) (by linarith only [h1]) (by linarith only [h2])
      (mul_ne_zero ht.ne' hd)
  rw [vb, vb, vb, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_pos'
  · intro w _
    by_cases hd : sN G h w = 0
    · unfold vshift
      rw [sN_lin, sN_lin]
      simp only [hd, mul_zero, add_zero]
      exact le_of_eq (by ring)
    · exact (strict w ((hterm w).resolve_right hd) hd).le
  · obtain ⟨w, hw, hd⟩ := hex
    exact ⟨w, mem_univ w, strict w hw hd⟩

theorem VCliqueProof_var (f : Finset V → ι → ℝ) (Q : Finset V) (hQ : IsCliqueF G Q)
    (hsupp : ∀ v, v ∉ Q → h v = 0) (hZ : ∑ v ∈ Q, h v * Zv G x v = 0) (t : ℝ) :
    varf f G (vshift x h t) + varf f G (vshift x h (-t)) ≤ 2 * varf f G x := by
  unfold vshift
  have hZt : ∀ s : ℝ, Z G (fun v => x v + s * h v) = Z G x := by
    intro s
    rw [Z, S_clique_perturb G x _ _ Q hQ (fun u hu => by simp [hsupp u hu]) (fun _ => True)]
    have : ∑ v ∈ Q, (x v + s * h v - x v) * S G x (fun J => Disjoint J (nb G v) ∧ True)
        (fun J => (fun _ => (1 : ℝ)) (insert v J)) = s * ∑ v ∈ Q, h v * Zv G x v := by
      rw [mul_sum]; apply sum_congr rfl; intro v _
      rw [Zv, S_congr (Q := fun J => Disjoint J (nb G v)) (g := fun _ => 1)
        (fun _ _ => by simp) (fun _ _ _ => rfl)]
      ring
    rw [this, hZ, mul_zero, add_zero]; rfl
  have mid (g : Finset V → ℝ) :
      S G (fun v => x v + t * h v) (fun _ => True) g / Z G x +
      S G (fun v => x v + (-t) * h v) (fun _ => True) g / Z G x =
      2 * (S G x (fun _ => True) g / Z G x) := by
    rw [← add_div, ← mul_div_assoc]
    congr 1
    rw [S_clique_perturb G x _ g Q hQ (fun u hu => by simp [hsupp u hu]) (fun _ => True),
        S_clique_perturb G x (fun v => x v + (-t) * h v) g Q hQ
          (fun u hu => by simp [hsupp u hu]) (fun _ => True)]
    rw [add_add_add_comm, ← sum_add_distrib, sum_eq_zero (fun v _ => by ring)]
    ring
  have sq (a b m : ℝ) (e : a + b = 2 * m) : 2 * m^2 ≤ a^2 + b^2 := by
    nlinarith only [sq_nonneg (a - b), congrArg (fun r : ℝ => r^2) e]
  simp only [varf, mf, hZt]
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro c _
  linarith only [mid (fun I => (f I c)^2), sq _ _ _ (mid (fun I => f I c))]

theorem clique_step {f : Finset V → ι → ℝ} {T c : ℝ} (hx : ∀ v, 0 < x v) (hT : ∑ v, x v ≤ T)
    (hgood : ∀ y : V → ℝ, (∀ v, 0 < y v) → ∑ v, y v ≤ T → c ≤ vgf f G y)
    (heq : vgf f G x = c) (Q : Finset V) (hQ : IsCliqueF G Q) (h : V → ℝ)
    (hsupp : ∀ v, v ∉ Q → h v = 0) (hsum : ∑ v ∈ Q, h v = 0)
    (hZ : ∑ v ∈ Q, h v * Zv G x v = 0) (hbd : ∀ v, |h v| ≤ 1)
    (hex : ∃ w, w ∉ Q ∧ sN G h w ≠ 0) : False := by
  have hsum' : ∑ v, h v = 0 := by
    rw [← hsum]; symm
    exact sum_subset (subset_univ Q) (fun v _ hv => hsupp v hv)
  obtain ⟨w, hw, hd⟩ := hex
  have : Nonempty V := ⟨w⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image univ x univ_nonempty
  let t := x m / 2
  have ht : 0 < t := half_pos (hx m)
  have small (v : V) : t < x v := lt_of_lt_of_le (half_lt_self (hx m)) (hm v (mem_univ v))
  have hp : ∀ v, 0 < vshift x h t v := by
    intro v
    unfold vshift
    nlinarith [small v, (abs_le.mp (hbd v)).1]
  have hn : ∀ v, 0 < vshift x h (-t) v := by
    intro v
    unfold vshift
    nlinarith [small v, (abs_le.mp (hbd v)).2]
  have budget (s : ℝ) : ∑ v, vshift x h s v ≤ T := by
    unfold vshift
    rw [sum_add_distrib, ← mul_sum, hsum', mul_zero, add_zero]
    exact hT
  have term (v : V) : h v = 0 ∨ sN G h v = 0 := by
    by_cases hv : v ∈ Q
    · right
      rw [sN, ← sum_subset (clique_subset_nb hQ hv) (fun u _ hu => hsupp u hu)]
      exact hsum
    · exact Or.inl (hsupp v hv)
  have hb := VCliqueProof_bench hx ht hp hn term ⟨w, hsupp w hw, hd⟩
  have hv := VCliqueProof_var f Q hQ hsupp hZ t
  have p := hgood _ hp (budget t)
  have n := hgood _ hn (budget (-t))
  unfold vgf at p n heq
  linarith only [p, n, heq, hb, hv]

end clique

/-! ### the missing edge -/

theorem center (f : Finset V → ι → ℝ) (G : SimpleGraph V) (x : V → ℝ)
    (hx : ∀ i, 0 < x i) (m : ι → ℝ) (v : ℝ) :
    S G x (fun _ => True) (fun I => ∑ c, (f I c - m c)^2 - v * 1) =
      Z G x * (varf f G x - v + ∑ c, (mf f G x c - m c)^2) := by
  have hz : Z G x ≠ 0 := (Z_pos (G := G) (fun i => (hx i).le)).ne'
  have pt : ∀ c, S G x (fun _ => True) (fun I => (f I c - m c)^2) =
      Z G x * ((S G x (fun _ => True) (fun I => (f I c)^2) / Z G x - (mf f G x c)^2) +
        (mf f G x c - m c)^2) := by
    intro c
    have e : ∀ I : Finset V, (f I c - m c)^2 = (f I c)^2 - 2*m c*(f I c) + (m c)^2*1 := by
      intro I; ring
    rw [S_congr (fun _ _ => Iff.rfl) (fun I _ _ => e I), S_add, S_sub, S_const_mul, S_const_mul,
      ← Z, mf]
    field_simp
    ring
  rw [S_sub, S_sum, S_const_mul, ← Z, sum_congr rfl (fun c _ => pt c), ← mul_sum,
    sum_add_distrib, ← varf]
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

private theorem balance {W R p q L A B C v d e g : ℝ}
    (hw : 0 < W) (hr : 0 < R) (hrw : R ≤ W) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : 0 ≤ L) (hc : v - C ≤ L) (hd : 0 ≤ d) (he : 0 ≤ e) (hg : 0 ≤ g)
    (h : p * (W * (A - v + d) + W * (B - v + e)) = -q * (R * (C - v + g))) :
    p * (A + B - 2*v) ≤ q * L := by
  apply le_of_mul_le_mul_left _ hw
  have h₁ := mul_nonneg (mul_nonneg hp hw.le) (add_nonneg hd he)
  have h₂ := mul_le_mul_of_nonneg_left (show v - C - g ≤ L from
    (sub_le_self _ hg).trans hc) (mul_nonneg hq hr.le)
  have h₃ := mul_le_mul_of_nonneg_left hrw (mul_nonneg hq hl)
  linarith only [h, h₁, h₂, h₃]

theorem loss (f : Finset V → ι → ℝ) {G : SimpleGraph V} {x : V → ℝ} {i j k : V} {a b t : ℝ}
    (hx : ∀ v, 0 < x v) (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k) (hne : i ≠ k)
    (ha : 0 < a) (hb : 0 < b)
    (hpos : ∀ v, 0 < vshift x (vdir i j k a b) t v)
    (hneg : ∀ v, 0 < vshift x (vdir i j k a b) (-t) v)
    (hv : a * vac G x i - vac G x j + b * vac G x k = 0)
    (L : ℝ) (hL : 0 < L) (hbound : varf f G x - varf f (addEdge G i k) x ≤ L) :
    x i * x k * (varf f G (vshift x (vdir i j k a b) t) +
        varf f G (vshift x (vdir i j k a b) (-t)) - 2 * varf f G x) ≤ 2 * t^2 * a * b * L := by
  let g : Finset V → ℝ := fun I => ∑ c, (f I c - mf f G x c)^2 - varf f G x * 1
  have base : S G x (fun _ => True) g = 0 := by
    simpa [g] using center f G x hx (mf f G x) (varf f G x)
  have sum : x i * x k * (S G (vshift x (vdir i j k a b) t) (fun _ => True) g +
      S G (vshift x (vdir i j k a b) (-t)) (fun _ => True) g) =
      -(2*t^2*a*b) * S (addEdge G i k) x (fun _ => True) g := by
    rw [VLossProof_expand x hij hjk hik hne a b t g,
        VLossProof_expand x hij hjk hik hne a b (-t) g, S_addEdge G x g hik hne, base]
    ring
  obtain ⟨heq, hle⟩ := VLossProof_mass (t := t) hx hij hjk hik hne ha hb hv
  unfold g at sum
  rw [center f G _ hpos, center f G _ hneg, center f (addEdge G i k) x hx, heq] at sum
  exact balance (Z_pos (fun v => (hpos v).le))
    (Z_pos (fun v => (hx v).le)) hle (mul_pos (hx i) (hx k)).le
    (by positivity) hL.le hbound (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) sum

private theorem balance_strict {W R p q L A B C v d e g : ℝ}
    (hw : 0 < W) (hr : 0 < R) (hrw : R ≤ W) (hp : 0 ≤ p) (hq : 0 < q)
    (hl : 0 ≤ L) (hc : v - C < L) (hd : 0 ≤ d) (he : 0 ≤ e) (hg : 0 ≤ g)
    (h : p * (W * (A - v + d) + W * (B - v + e)) = -q * (R * (C - v + g))) :
    p * (A + B - 2*v) < q * L := by
  apply lt_of_mul_lt_mul_left _ hw.le
  have h₁ := mul_nonneg (mul_nonneg hp hw.le) (add_nonneg hd he)
  have h₂ := mul_lt_mul_of_pos_left (show v - C - g < L from
    (sub_le_self _ hg).trans_lt hc) (mul_pos hq hr)
  have h₃ := mul_le_mul_of_nonneg_left hrw (mul_nonneg hq.le hl)
  linarith only [h, h₁, h₂, h₃]

/-- `loss` with a strict comparison of the two graphs, which also allows `L = 0`. -/
theorem loss_strict (f : Finset V → ι → ℝ) {G : SimpleGraph V} {x : V → ℝ} {i j k : V}
    {a b t : ℝ} (hx : ∀ v, 0 < x v) (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k)
    (hne : i ≠ k) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hpos : ∀ v, 0 < vshift x (vdir i j k a b) t v)
    (hneg : ∀ v, 0 < vshift x (vdir i j k a b) (-t) v)
    (hv : a * vac G x i - vac G x j + b * vac G x k = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbound : varf f G x - varf f (addEdge G i k) x < L) :
    x i * x k * (varf f G (vshift x (vdir i j k a b) t) +
        varf f G (vshift x (vdir i j k a b) (-t)) - 2 * varf f G x) < 2 * t^2 * a * b * L := by
  let g : Finset V → ℝ := fun I => ∑ c, (f I c - mf f G x c)^2 - varf f G x * 1
  have base : S G x (fun _ => True) g = 0 := by
    simpa [g] using center f G x hx (mf f G x) (varf f G x)
  have sum : x i * x k * (S G (vshift x (vdir i j k a b) t) (fun _ => True) g +
      S G (vshift x (vdir i j k a b) (-t)) (fun _ => True) g) =
      -(2*t^2*a*b) * S (addEdge G i k) x (fun _ => True) g := by
    rw [VLossProof_expand x hij hjk hik hne a b t g,
        VLossProof_expand x hij hjk hik hne a b (-t) g, S_addEdge G x g hik hne, base]
    ring
  obtain ⟨heq, hle⟩ := VLossProof_mass (t := t) hx hij hjk hik hne ha hb hv
  unfold g at sum
  rw [center f G _ hpos, center f G _ hneg, center f (addEdge G i k) x hx, heq] at sum
  exact balance_strict (Z_pos (fun v => (hpos v).le))
    (Z_pos (fun v => (hx v).le)) hle (mul_pos (hx i) (hx k)).le
    (by positivity) hL hbound (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) sum

theorem VPathProof_total {V : Type u} [Fintype V] (x : V → ℝ)
    (i j k : V) {a b : ℝ} (hab : a + b = 1) (s : ℝ) :
    ∑ v, vshift x (vdir i j k a b) s v = ∑ v, x v := by
  have hz : ∑ v, vdir i j k a b v = 0 := by
    simp [vdir, sum_add_distrib]
    linarith only [hab]
  unfold vshift
  rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]

theorem VPathProof_step {V : Type u} [Fintype V] {x : V → ℝ}
    (hx : ∀ v, 0 < x v) {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∃ t : ℝ, 0 < t ∧ (∀ v, 0 < vshift x (vdir i j k a b) t v) ∧
      ∀ v, 0 < vshift x (vdir i j k a b) (-t) v := by
  have hbd : ∀ v, |vdir i j k a b v| ≤ 1 := by
    intro v
    by_cases hi : v = i
    · subst v
      simp [vdir, hij, hik, abs_of_pos ha]
      linarith only [hab, hb]
    by_cases hj : v = j
    · subst v
      simp [vdir, hi, hjk]
    by_cases hk : v = k
    · subst v
      simp [vdir, hi, hj, abs_of_pos hb]
      linarith only [hab, ha]
    simp [vdir, hi, hj, hk]
  obtain ⟨m, -, hm⟩ := exists_min_image univ x ⟨j, mem_univ j⟩
  have ht := half_pos (hx m)
  have hlt : ∀ v, x m / 2 < x v :=
    fun v => (half_lt_self (hx m)).trans_le (hm v (mem_univ v))
  refine ⟨x m / 2, ht, ?_, ?_⟩
  · intro v
    unfold vshift
    nlinarith only [hlt v, mul_le_mul_of_nonneg_left (abs_le.mp (hbd v)).1 ht.le]
  · intro v
    unfold vshift
    nlinarith only [hlt v, mul_le_mul_of_nonneg_left (abs_le.mp (hbd v)).2 ht.le]

theorem path_step {f : Finset V → ι → ℝ} {G : SimpleGraph V} {x : V → ℝ} {T c : ℝ}
    (hx : ∀ v, 0 < x v) (hT : ∑ v, x v ≤ T)
    (hmin : ∀ y : V → ℝ, (∀ v, 0 < y v) → ∑ v, y v ≤ T → c ≤ vgf f G y)
    (heq : vgf f G x = c) {i j k : V} (hij : G.Adj i j) (hjk : G.Adj j k) (hnon : ¬ G.Adj i k)
    (hik : i ≠ k) (hedge : c ≤ vgf f (addEdge G i k) x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hvac : a * vac G x i - vac G x j + b * vac G x k = 0) : False := by
  obtain ⟨t, ht, hp, hm⟩ := VPathProof_step hx (G.ne_of_adj hij) (G.ne_of_adj hjk) hik ha hb hab
  obtain ⟨hL, hgain⟩ := vt_gain hx hij hjk hnon hik ha hb hab ht hp hm
  have hcost : varf f G x - varf f (addEdge G i k) x ≤ vb G x - vb (addEdge G i k) x := by
    unfold vgf at heq hedge
    linarith only [heq, hedge]
  have hloss := loss f hx hij hjk hnon hik ha hb hp hm hvac _ hL hcost
  have hpos := hmin _ hp ((VPathProof_total x i j k hab t).trans_le hT)
  have hneg := hmin _ hm ((VPathProof_total x i j k hab (-t)).trans_le hT)
  apply (not_le_of_gt (hloss.trans_lt hgain))
  -- Compare the centered differences at the same two feasible points.
  apply mul_le_mul_of_nonneg_left _ (mul_pos (hx i) (hx k)).le
  unfold vgf at hpos hneg heq
  linarith only [hpos, hneg, heq]

/-! ### ordering of vacancies -/

omit [Fintype V] in
private theorem vdir_off {i j k v : V} (a c : ℝ) (hi : v ≠ i) (hj : v ≠ j) (hk : v ≠ k) :
    vdir i j k a c v = 0 := by simp [vdir, hi, hj, hk]

omit [Fintype V] in
private theorem vdir_i {i j k : V} (a c : ℝ) (hij : i ≠ j) (hik : i ≠ k) : vdir i j k a c i = a := by
  simp [vdir, hij, hik]

omit [Fintype V] in
private theorem vdir_j {i j k : V} (a c : ℝ) (hij : i ≠ j) (hjk : j ≠ k) : vdir i j k a c j = -1 := by
  simp [vdir, hij.symm, hjk]

omit [Fintype V] in
private theorem vdir_k {i j k : V} (a c : ℝ) (hik : i ≠ k) (hjk : j ≠ k) : vdir i j k a c k = c := by
  simp [vdir, hik.symm, hjk.symm]

theorem sN_vdir (G : SimpleGraph V) (i j k : V) (a c : ℝ) (w : V) :
    sN G (vdir i j k a c) w =
      (if i ∈ nb G w then a else 0) + (if j ∈ nb G w then -1 else 0) +
        (if k ∈ nb G w then c else 0) := by
  simp [sN, vdir, sum_add_distrib]

private theorem exists_distinguish {G : SimpleGraph V} {i j : V} (hij : G.Adj i j)
    (hne : nb G i ≠ nb G j) :
    ∃ w, w ≠ i ∧ w ≠ j ∧ ¬ (i ∈ nb G w ↔ j ∈ nb G w) := by
  have : ∃ w, ¬ (w ∈ nb G i ↔ w ∈ nb G j) := by
    by_contra hc; push Not at hc; exact hne (Finset.ext hc)
  obtain ⟨w, hw⟩ := this
  have hi1 : i ∈ nb G i := self_mem_nb G i
  have hi2 : i ∈ nb G j := mem_nb.2 (Or.inr hij.symm)
  have hj1 : j ∈ nb G i := mem_nb.2 (Or.inr hij)
  have hj2 : j ∈ nb G j := self_mem_nb G j
  refine ⟨w, ?_, ?_, ?_⟩
  · rintro rfl; exact hw ⟨fun _ => hi2, fun _ => hi1⟩
  · rintro rfl; exact hw ⟨fun _ => hj2, fun _ => hj1⟩
  · rwa [mem_nb_comm (u := i), mem_nb_comm (u := j)]

private theorem vdir_abs_le {i j k : V} {a c : ℝ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : |a| ≤ 1) (hc : |c| ≤ 1) (v : V) : |vdir i j k a c v| ≤ 1 := by
  by_cases hvi : v = i
  · subst hvi; rw [vdir_i a c hij hik]; exact ha
  by_cases hvj : v = j
  · subst hvj; rw [vdir_j a c hij hjk]; norm_num
  by_cases hvk : v = k
  · subst hvk; rw [vdir_k a c hik hjk]; exact hc
  rw [vdir_off a c hvi hvj hvk]; simp

set_option maxHeartbeats 1200000 in
theorem ordered {f : Finset V → ι → ℝ} {G : SimpleGraph V} {x : V → ℝ} {T c : ℝ}
    (hx : ∀ v, 0 < x v) (hT : ∑ v, x v ≤ T)
    (hgood : ∀ y : V → ℝ, (∀ v, 0 < y v) → ∑ v, y v ≤ T → c ≤ vgf f G y)
    (hedge : ∀ i j k, G.Adj i j → G.Adj j k → i ≠ k → ¬ G.Adj i k → c ≤ vgf f (addEdge G i k) x)
    (heq : vgf f G x = c) (htw : ∀ i j, G.Adj i j → nb G i ≠ nb G j) :
    (∀ i j, G.Adj i j → vac G x i ≠ vac G x j) ∧
    (∀ i j k, G.Adj i j → G.Adj j k → i ≠ k → vac G x i < vac G x j → vac G x j < vac G x k →
      False) := by
  constructor
  · intro i j hij he
    have hne : i ≠ j := G.ne_of_adj hij
    have hZ := Z_pos (G := G) (fun v => (hx v).le)
    have hZv : Zv G x i = Zv G x j := by
      have : Zv G x i / Z G x = Zv G x j / Z G x := he
      field_simp at this; linarith
    obtain ⟨w, hwi, hwj, hw⟩ := exists_distinguish hij (htw i j hij)
    refine clique_step hx hT hgood heq {i, j} ?_ (vdir i j j 1 0) ?_ ?_ ?_ ?_ ?_
    · intro u hu v hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hij
      · exact hij.symm
      · exact (huv rfl).elim
    · intro v hv
      simp only [mem_insert, mem_singleton, not_or] at hv
      simp [vdir, hv.1, hv.2]
    · rw [sum_pair hne]; simp [vdir, hne, hne.symm]
    · rw [sum_pair hne]; simp [vdir, hne, hne.symm, hZv]
    · intro v; simp only [vdir]; split_ifs <;> norm_num
    · refine ⟨w, by simp [hwi, hwj], ?_⟩
      rw [sN_vdir]
      by_cases hi : i ∈ nb G w <;> by_cases hj : j ∈ nb G w <;> simp_all
  · intro i j k hij hjk hik' h1 h2
    have hne_ij : i ≠ j := G.ne_of_adj hij
    have hne_jk : j ≠ k := G.ne_of_adj hjk
    set ai := vac G x i
    set aj := vac G x j
    set ak := vac G x k
    have hd : 0 < ak - ai := by linarith
    set hi := (ak - aj) / (ak - ai) with hhi
    set hk := (aj - ai) / (ak - ai) with hhk
    have hi0 : 0 < hi := div_pos (by linarith) hd
    have hk0 : 0 < hk := div_pos (by linarith) hd
    have hs : hi + hk = 1 := by rw [hhi, hhk]; field_simp; ring
    have hvac : hi * ai - aj + hk * ak = 0 := by rw [hhi, hhk]; field_simp; ring
    by_cases hik : G.Adj i k
    · have hZ := Z_pos (G := G) (fun v => (hx v).le)
      have e : ∀ v, Zv G x v = vac G x v * Z G x := fun v => (div_mul_cancel₀ _ hZ.ne').symm
      obtain ⟨w, hwi, hwj, hw⟩ := exists_distinguish hij (htw i j hij)
      have hwk : w ≠ k := by
        rintro rfl
        exact hw ⟨fun _ => mem_nb.2 (Or.inr hjk.symm), fun _ => mem_nb.2 (Or.inr hik.symm)⟩
      have hiQ : i ∉ ({j, k} : Finset V) := by simp [hne_ij, hik']
      refine clique_step hx hT hgood heq {i, j, k} ?_ (vdir i j k hi hk)
        ?_ ?_ ?_ ?_ ?_
      · intro u hu v hv huv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact (huv rfl).elim | assumption | exact G.adj_symm ‹_›
      · intro v hv
        simp only [mem_insert, mem_singleton, not_or] at hv
        exact vdir_off _ _ hv.1 hv.2.1 hv.2.2
      · rw [sum_insert hiQ, sum_pair hne_jk, vdir_i _ _ hne_ij hik', vdir_j _ _ hne_ij hne_jk,
          vdir_k _ _ hik' hne_jk]; linarith
      · rw [sum_insert hiQ, sum_pair hne_jk, vdir_i _ _ hne_ij hik', vdir_j _ _ hne_ij hne_jk,
          vdir_k _ _ hik' hne_jk, e, e, e]
        linear_combination Z G x * hvac
      · exact vdir_abs_le hne_ij hik' hne_jk (by rw [abs_le]; constructor <;> linarith)
          (by rw [abs_le]; constructor <;> linarith)
      · refine ⟨w, by simp [hwi, hwj, hwk], ?_⟩
        rw [sN_vdir]
        by_cases a : i ∈ nb G w <;> by_cases b : j ∈ nb G w <;> by_cases c' : k ∈ nb G w <;>
          simp only [a, b, c', ite_true, ite_false] <;> first
            | (exfalso; exact hw ⟨fun _ => b, fun _ => a⟩)
            | (exfalso; exact hw ⟨fun h => (a h).elim, fun h => (b h).elim⟩)
            | (intro h0; linarith)
    · exact path_step hx hT hgood heq hij hjk hik hik' (hedge i j k hij hjk hik' hik) hi0 hk0 hs hvac

end Stat
end DaviesKangOccupancy
