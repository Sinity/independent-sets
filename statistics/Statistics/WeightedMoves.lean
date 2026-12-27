import Statistics.Score

/-!
# The two perturbations for a sum of vertex weights

* `clique_chord`: the gap is concave along a direction that is supported on a clique and preserves
  the total activity and the partition function, with the consequences of equality.
* `edge_step`: at a minimizer on a fixed total, a vertex whose vacancy probability is strictly
  between those of two nonadjacent neighbors forces a smaller gap after joining the neighbors.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]

/-! ### scalar estimates -/

theorem sq_rem {d y : ℝ} (hd : 0 < d) (hy : 0 < d + y) :
    1 / (d + y) ^ 2 - (1 / d ^ 2 - 2 * y / d ^ 3) =
      y ^ 2 * (d + 2 * (d + y)) / (d ^ 3 * (d + y) ^ 2) := by
  field_simp
  ring

/-- the chord excess of `1 / d²`. -/
theorem chord_excess {d u s t : ℝ} (hd : 0 < d) (hs : 0 < s) (ht : 0 < t) (hp : 0 < d + s * u)
    (hm : 0 < d + -t * u) :
    0 ≤ t * (1 / (d + s * u) ^ 2) + s * (1 / (d + -t * u) ^ 2) - (s + t) * (1 / d ^ 2) ∧
    (u ≠ 0 →
      0 < t * (1 / (d + s * u) ^ 2) + s * (1 / (d + -t * u) ^ 2) - (s + t) * (1 / d ^ 2)) := by
  have e : t * (1 / (d + s * u) ^ 2) + s * (1 / (d + -t * u) ^ 2) - (s + t) * (1 / d ^ 2) =
      t * ((s * u) ^ 2 * (d + 2 * (d + s * u)) / (d ^ 3 * (d + s * u) ^ 2)) +
      s * ((-t * u) ^ 2 * (d + 2 * (d + -t * u)) / (d ^ 3 * (d + -t * u) ^ 2)) := by
    rw [← sq_rem hd hp, ← sq_rem hd hm]
    ring
  rw [e]
  constructor
  · positivity
  · intro hu
    have : -t * u ≠ 0 := mul_ne_zero (neg_ne_zero.2 ht.ne') hu
    positivity

/-! ### clique directions -/

section clique
variable {G : SimpleGraph V} {x h : V → ℝ}

theorem S_shift (f : Finset V → ℝ) (Q : Finset V) (hQ : IsCliqueF G Q)
    (hsupp : ∀ v, v ∉ Q → h v = 0) (s : ℝ) :
    S G (vshift x h s) (fun _ => True) f =
      S G x (fun _ => True) f + s * ∑ v ∈ Q, h v * Ev G x v f := by
  rw [S_clique_perturb G x (vshift x h s) f Q hQ (fun u hu => by simp [vshift, hsupp u hu])
    (fun _ => True), mul_sum]
  congr 1
  apply sum_congr rfl
  intro v _
  simp only [and_true, vshift, Ev]
  ring

theorem clique_chord (w : V → ℝ) (hx : ∀ v, 0 ≤ x v) (Q : Finset V) (hQ : IsCliqueF G Q)
    (hsupp : ∀ v, v ∉ Q → h v = 0) (hsum : ∑ v ∈ Q, h v = 0)
    (hZ : ∑ v ∈ Q, h v * Zv G x v = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : ∀ v, 0 ≤ vshift x h s v) (hm : ∀ v, 0 ≤ vshift x h (-t) v) :
    t * gw G w (vshift x h s) + s * gw G w (vshift x h (-t)) ≤ (s + t) * gw G w x ∧
    (t * gw G w (vshift x h s) + s * gw G w (vshift x h (-t)) = (s + t) * gw G w x →
      ∑ v ∈ Q, h v * Ev G x v (fun I => ∑ u ∈ I, w u) = 0 ∧
      ∀ v, v ∉ Q → 0 < x v → w v ≠ 0 → sN G h v = 0) := by
  have hZt : ∀ r : ℝ, Z G (vshift x h r) = Z G x := by
    intro r
    rw [Z, S_shift _ Q hQ hsupp]
    have : ∑ v ∈ Q, h v * Ev G x v (fun _ => 1) = 0 := hZ
    rw [this, mul_zero, add_zero]; rfl
  have hZ0 := Z_pos (G := G) hx
  set δ := ∑ v ∈ Q, h v * Ev G x v (fun I => ∑ u ∈ I, w u) with hδ
  have hvar : t * varf (wscore w) G (vshift x h s) + s * varf (wscore w) G (vshift x h (-t)) =
      (s + t) * varf (wscore w) G x - s * t * (s + t) * (δ / Z G x) ^ 2 := by
    simp only [varf_score, hZt]
    rw [S_shift _ Q hQ hsupp, S_shift _ Q hQ hsupp, S_shift _ Q hQ hsupp, S_shift _ Q hQ hsupp,
      ← hδ]
    field_simp
    ring
  -- the benchmark, term by term
  have hterm : ∀ v, 0 ≤ t * (vshift x h s v * w v ^ 2 / (1 + sN G (vshift x h s) v) ^ 2) +
      s * (vshift x h (-t) v * w v ^ 2 / (1 + sN G (vshift x h (-t)) v) ^ 2) -
      (s + t) * (x v * w v ^ 2 / (1 + sN G x v) ^ 2) ∧
      (v ∉ Q → 0 < x v → w v ≠ 0 → sN G h v ≠ 0 →
        0 < t * (vshift x h s v * w v ^ 2 / (1 + sN G (vshift x h s) v) ^ 2) +
      s * (vshift x h (-t) v * w v ^ 2 / (1 + sN G (vshift x h (-t)) v) ^ 2) -
      (s + t) * (x v * w v ^ 2 / (1 + sN G x v) ^ 2)) := by
    intro v
    have d0 := sN_nonneg (G := G) hx v
    have d1 := sN_nonneg (G := G) hp v
    have d2 := sN_nonneg (G := G) hm v
    unfold vshift at d1 d2 ⊢
    rw [sN_lin] at d1 d2
    rw [sN_lin, sN_lin]
    by_cases hv : v ∈ Q
    · have h0 : sN G h v = 0 := by
        rw [sN, ← sum_subset (clique_subset_nb hQ hv) (fun u _ hu => hsupp u hu)]
        exact hsum
      refine ⟨le_of_eq ?_, fun h => absurd hv h⟩
      rw [h0]; simp only [mul_zero, add_zero]; ring
    · have h0 := hsupp v hv
      have hc := chord_excess (d := 1 + sN G x v) (u := sN G h v) (by linarith) hs ht
        (by linarith) (by linarith)
      have e : t * ((x v + s * h v) * w v ^ 2 / (1 + (sN G x v + s * sN G h v)) ^ 2) +
          s * ((x v + -t * h v) * w v ^ 2 / (1 + (sN G x v + -t * sN G h v)) ^ 2) -
          (s + t) * (x v * w v ^ 2 / (1 + sN G x v) ^ 2) =
          x v * w v ^ 2 * (t * (1 / (1 + sN G x v + s * sN G h v) ^ 2) +
            s * (1 / (1 + sN G x v + -t * sN G h v) ^ 2) -
              (s + t) * (1 / (1 + sN G x v) ^ 2)) := by
        rw [h0, ← add_assoc, ← add_assoc]; ring
      rw [e]
      refine ⟨mul_nonneg (mul_nonneg (hx v) (sq_nonneg _)) hc.1, fun _ hxv hw hu => ?_⟩
      exact mul_pos (mul_pos hxv (by positivity)) (hc.2 hu)
  have hb : t * vbw G w (vshift x h s) + s * vbw G w (vshift x h (-t)) - (s + t) * vbw G w x =
      ∑ v, (t * (vshift x h s v * w v ^ 2 / (1 + sN G (vshift x h s) v) ^ 2) +
      s * (vshift x h (-t) v * w v ^ 2 / (1 + sN G (vshift x h (-t)) v) ^ 2) -
      (s + t) * (x v * w v ^ 2 / (1 + sN G x v) ^ 2)) := by
    unfold vbw
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have hb0 := sum_nonneg (s := univ) fun v _ => (hterm v).1
  rw [← hb] at hb0
  have hq : 0 ≤ s * t * (s + t) * (δ / Z G x) ^ 2 := by positivity
  have key : t * gw G w (vshift x h s) + s * gw G w (vshift x h (-t)) =
      (s + t) * gw G w x - s * t * (s + t) * (δ / Z G x) ^ 2 -
      (t * vbw G w (vshift x h s) + s * vbw G w (vshift x h (-t)) - (s + t) * vbw G w x) := by
    unfold gw
    linear_combination hvar
  refine ⟨by rw [key]; linarith, fun he => ?_⟩
  rw [key] at he
  constructor
  · have h1 : s * t * (s + t) * (δ / Z G x) ^ 2 = 0 := by linarith
    have h2 : (δ / Z G x) ^ 2 = 0 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    have h3 := (pow_eq_zero_iff two_ne_zero).1 h2
    exact (div_eq_zero_iff.1 h3).resolve_right hZ0.ne'
  · intro v hv hxv hw
    by_contra hu
    have h1 : t * vbw G w (vshift x h s) + s * vbw G w (vshift x h (-t)) - (s + t) * vbw G w x = 0 := by
      linarith
    rw [hb] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun v _ => (hterm v).1).1 h1 v (mem_univ v)
    exact ((hterm v).2 hv hxv hw hu).ne' h2

end clique

/-! ### the missing edge -/

private theorem row_tan {d x h s t : ℝ} (hd : 0 < d) (hp : 0 < d + t * s) (hm : 0 < d + -t * s)
    (xp : 0 < x + t * h) (xm : 0 < x + -t * h) :
    -4 * t ^ 2 * h * s / d ^ 3 ≤
      (x + t * h) / (d + t * s) ^ 2 + (x + -t * h) / (d + -t * s) ^ 2 - 2 * (x / d ^ 2) := by
  have tan : ∀ {y z : ℝ}, 0 < d + y → 0 < z → z * (1 / d ^ 2 - 2 * y / d ^ 3) ≤ z / (d + y) ^ 2 := by
    intro y z hy hz
    rw [← mul_one_div z]
    apply mul_le_mul_of_nonneg_left _ hz.le
    apply sub_nonneg.mp
    rw [sq_rem hd hy]
    positivity
  refine le_trans ?_ (sub_le_sub (add_le_add (tan hp xp) (tan hm xm)) le_rfl)
  apply le_of_eq
  ring

private theorem edge_drop {d x y : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ x / d ^ 2 - x / (d + y) ^ 2 ∧ x / d ^ 2 - x / (d + y) ^ 2 ≤ 2 * x * y / d ^ 3 := by
  have hp := add_pos hd hy
  constructor
  · apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left hx.le (by positivity) (by nlinarith)
  · have h : 1 / d ^ 2 - 2 * y / d ^ 3 ≤ 1 / (d + y) ^ 2 := by
      apply sub_nonneg.mp
      rw [sq_rem hd hp]
      positivity
    have hmul := mul_le_mul_of_nonneg_left h hx.le
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]

theorem sum_two (f : V → ℝ) {i k : V} (hne : i ≠ k)
    (ho : ∀ w, w ≠ i → w ≠ k → f w = 0) : ∑ w, f w = f i + f k := by
  rw [← sum_pair hne]
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  simp only [mem_insert, mem_singleton, not_or] at hv
  exact ho v hv.1 hv.2

/-- Weighted form of the benchmark comparison. -/
theorem weighted_gain (w : V → ℝ) {G : SimpleGraph V} {x : V → ℝ} {i j k : V} {a b t : ℝ}
    (hx : ∀ v, 0 < x v) (hij : G.Adj i j) (hjk : G.Adj j k) (hik : ¬ G.Adj i k) (hne : i ≠ k)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hp : ∀ v, 0 < vshift x (vdir i j k a b) t v)
    (hm : ∀ v, 0 < vshift x (vdir i j k a b) (-t) v) :
    0 ≤ vbw G w x - vbw (addEdge G i k) w x ∧
    2 * t ^ 2 * a * b * (vbw G w x - vbw (addEdge G i k) w x) ≤
      x i * x k * (vbw G w (vshift x (vdir i j k a b) t) +
        vbw G w (vshift x (vdir i j k a b) (-t)) - 2 * vbw G w x) := by
  have pos : ∀ {y : V → ℝ}, (∀ v, 0 < y v) → ∀ v, 0 < 1 + sN G y v := fun hy v =>
    add_pos_of_pos_of_nonneg one_pos (sN_nonneg (fun w => (hy w).le) v)
  -- the drop
  have hki : k ∉ nb G i := fun h => (mem_nb.mp h).elim hne.symm hik
  have hik2 : i ∉ nb G k := fun h => hki (mem_nb_comm.mp h)
  have si : sN (addEdge G i k) x i = sN G x i + x k := by
    rw [sN, nb_addEdge_i hne, sum_insert hki, sN, add_comm]
  have sk : sN (addEdge G i k) x k = sN G x k + x i := by
    rw [sN, nb_addEdge_k hne, sum_insert hik2, sN, add_comm]
  have hi := edge_drop (pos hx i) (hx i) (hx k)
  have hk := edge_drop (pos hx k) (hx k) (hx i)
  have hdrop : vbw G w x - vbw (addEdge G i k) w x =
      w i ^ 2 * (x i / (1 + sN G x i) ^ 2 - x i / (1 + sN G x i + x k) ^ 2) +
      w k ^ 2 * (x k / (1 + sN G x k) ^ 2 - x k / (1 + sN G x k + x i) ^ 2) := by
    unfold vbw
    rw [← sum_sub_distrib, sum_two _ hne, si, sk, ← add_assoc, ← add_assoc]
    · ring
    · intro v hvi hvk
      simp only [sN, nb_addEdge_other hvi hvk, sub_self]
  have hwi := sq_nonneg (w i)
  have hwk := sq_nonneg (w k)
  have hup : vbw G w x - vbw (addEdge G i k) w x ≤
      w i ^ 2 * (2 * x i * x k / (1 + sN G x i) ^ 3) +
        w k ^ 2 * (2 * x k * x i / (1 + sN G x k) ^ 3) := by
    rw [hdrop]
    exact add_le_add (mul_le_mul_of_nonneg_left hi.2 hwi) (mul_le_mul_of_nonneg_left hk.2 hwk)
  refine ⟨by rw [hdrop]; exact add_nonneg (mul_nonneg hwi hi.1) (mul_nonneg hwk hk.1), ?_⟩
  -- the second difference
  set h := vdir i j k a b with hh
  have nij := G.ne_of_adj hij
  have njk := G.ne_of_adj hjk
  have hki' : ¬ G.Adj k i := fun h => hik h.symm
  have hsec : ∑ v, w v ^ 2 * (-4 * t ^ 2 * h v * sN G h v / (1 + sN G x v) ^ 3) ≤
      vbw G w (vshift x h t) + vbw G w (vshift x h (-t)) - 2 * vbw G w x := by
    unfold vbw
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro v _
    have p := pos hp v
    have m := pos hm v
    have p1 := hp v
    have m1 := hm v
    unfold vshift at p m p1 m1 ⊢
    rw [sN_lin, ← add_assoc] at p m
    rw [sN_lin, sN_lin, ← add_assoc, ← add_assoc]
    have := mul_le_mul_of_nonneg_left (row_tan (pos hx v) p m p1 m1) (sq_nonneg (w v))
    refine this.trans (le_of_eq ?_)
    ring
  have s1 : sN G h i = -b := by
    rw [hh, Stat.sN_vdir]
    simp [mem_nb, hij, hne.symm, hik]
    linarith
  have s2 : sN G h k = -a := by
    rw [hh, Stat.sN_vdir]
    simp [mem_nb, hjk.symm, hne, hki']
    linarith
  have s3 : sN G h j = 0 := by
    rw [hh, Stat.sN_vdir]
    simp [mem_nb, hij.symm, hjk]
    linarith
  have hcross : ∑ v, w v ^ 2 * (-4 * t ^ 2 * h v * sN G h v / (1 + sN G x v) ^ 3) =
      w i ^ 2 * (4 * t ^ 2 * a * b / (1 + sN G x i) ^ 3) +
        w k ^ 2 * (4 * t ^ 2 * b * a / (1 + sN G x k) ^ 3) := by
    rw [sum_two _ hne]
    · have e1 : h i = a := by simp [hh, vdir, nij, hne]
      have e2 : h k = b := by simp [hh, vdir, hne.symm, njk.symm]
      rw [s1, s2, e1, e2]; ring
    · intro v hvi hvk
      by_cases hvj : v = j
      · subst hvj; rw [s3]; simp
      · have : h v = 0 := by simp [hh, vdir, hvi, hvj, hvk]
        rw [this]; simp
  rw [hcross] at hsec
  refine le_trans (mul_le_mul_of_nonneg_left hup (show 0 ≤ 2 * t ^ 2 * a * b by positivity)) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsec (mul_pos (hx i) (hx k)).le)
  ring

theorem edge_step {w : V → ℝ} {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ v, 0 < x v)
    (hmin : ∀ y : V → ℝ, (∀ v, 0 < y v) → ∑ v, y v = ∑ v, x v → gw G w x ≤ gw G w y)
    {i j k : V} (hij : G.Adj i j) (hjk : G.Adj j k) (hnon : ¬ G.Adj i k) (hik : i ≠ k)
    (hedge : gw G w x < gw (addEdge G i k) w x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hvac : a * vac G x i - vac G x j + b * vac G x k = 0) : False := by
  obtain ⟨t, ht, hp, hm⟩ :=
    Stat.VPathProof_step hx (G.ne_of_adj hij) (G.ne_of_adj hjk) hik ha hb hab
  obtain ⟨hL, hgain⟩ := weighted_gain w hx hij hjk hnon hik ha hb hab hp hm
  have hcost : varf (wscore w) G x - varf (wscore w) (addEdge G i k) x <
      vbw G w x - vbw (addEdge G i k) w x := by
    unfold gw at hedge
    linarith only [hedge]
  have hloss := Stat.loss_strict (wscore w) hx hij hjk hnon hik ha hb ht hp hm hvac _ hL hcost
  have hpos := hmin _ hp (Stat.VPathProof_total x i j k hab t)
  have hneg := hmin _ hm (Stat.VPathProof_total x i j k hab (-t))
  apply (not_le_of_gt (hloss.trans_le hgain))
  apply mul_le_mul_of_nonneg_left _ (mul_pos (hx i) (hx k)).le
  unfold gw at hpos hneg
  linarith only [hpos, hneg]

end DaviesKangOccupancy
