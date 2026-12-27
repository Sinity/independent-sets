import Statistics.Triangle
import Statistics.Unequal

/-!
# Disconnected graphs and vertices of activity zero
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]

/-! ### restriction to the positive activities -/

theorem good_of_support (G : SimpleGraph V) (w : V → ℝ) {y : V → ℝ} (hy : ∀ v, 0 ≤ y v)
    (h : Good (G.comap (HardCore.inc y)) (w ∘ HardCore.inc y) (y ∘ HardCore.inc y)) :
    Good G w y := by
  unfold Good at h ⊢
  rw [gw_transport G (HardCore.inc y) w y (HardCore.off_support hy)]
  refine ⟨h.1, fun h0 => ?_⟩
  obtain ⟨r1, r2⟩ := h.2 h0
  exact ⟨fun u v hu hv huv => r1 ⟨u, hu⟩ ⟨v, hv⟩ hu hv huv,
    fun u v t hu hv ht huv hvt hut hn => r2 ⟨u, hu⟩ ⟨v, hv⟩ ⟨t, ht⟩ hu hv ht huv hvt
      (fun h => hut (congrArg Subtype.val h)) hn⟩

omit [Fintype V] in
theorem clawFree_comap {W : Type*} {G : SimpleGraph V} (g : W ↪ V) (hG : HardCore.ClawFree G) :
    HardCore.ClawFree (G.comap g) := fun c a b d h1 h2 h3 h4 h5 h6 =>
  hG (g c) (g a) (g b) (g d) h1 h2 h3 (g.injective.ne h4) (g.injective.ne h5) (g.injective.ne h6)

/-! ### parts without edges between them -/

/-- the activities on `A`. -/
def part (A : Finset V) (x : V → ℝ) (v : V) : ℝ := if v ∈ A then x v else 0

omit [Fintype V] in
theorem part_nonneg (A : Finset V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (v : V) : 0 ≤ part A x v := by
  unfold part; split_ifs
  · exact hx v
  · exact le_rfl

section split
variable {G : SimpleGraph V} {A : Finset V} (hA : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A)
include hA

theorem split_S (x : V → ℝ) (φ ψ : Finset V → ℝ) :
    S G x (fun _ => True) (fun I => φ (I ∩ A) * ψ (I \ A)) =
      S G (part A x) (fun _ => True) φ * S G (part Aᶜ x) (fun _ => True) ψ := by
  rw [HardCore.S_supported G (part A x) A (fun v hv => by simp [part, hv]),
    HardCore.S_supported G (part Aᶜ x) Aᶜ (fun v hv => by
      rw [mem_compl, not_not] at hv; simp [part, hv]), sum_mul_sum, ← sum_product', S_def]
  symm
  apply sum_nbij' (fun p : Finset V × Finset V => p.1 ∪ p.2) (fun I => (I ∩ A, I \ A))
  · intro p _; exact mem_univ _
  · intro I _
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨inter_subset_right, fun v hv => mem_compl.2 (mem_sdiff.1 hv).2⟩
  · rintro ⟨J, K⟩ hp
    rw [mem_product, mem_powerset, mem_powerset] at hp
    have hK : ∀ v ∈ K, v ∉ A := fun v hv => mem_compl.1 (hp.2 hv)
    simp only [Prod.mk.injEq]
    constructor <;> ext v <;> simp only [mem_inter, mem_union, mem_sdiff]
    · exact ⟨fun h => h.1.resolve_right fun hk => hK v hk h.2, fun h => ⟨Or.inl h, hp.1 h⟩⟩
    · exact ⟨fun h => h.1.resolve_left fun hj => h.2 (hp.1 hj), fun h => ⟨Or.inr h, hK v h⟩⟩
  · intro I _
    ext v; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  · rintro ⟨J, K⟩ hp
    rw [mem_product, mem_powerset, mem_powerset] at hp
    have hK : ∀ v ∈ K, v ∉ A := fun v hv => mem_compl.1 (hp.2 hv)
    have hJ : ∀ v ∈ J, v ∈ A := fun v hv => hp.1 hv
    have hdis : Disjoint J K := disjoint_left.2 fun v hj hk => hK v hk (hJ v hj)
    have e1 : (J ∪ K) ∩ A = J := by
      ext v; simp only [mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_right fun hk => hK v hk h.2, fun h => ⟨Or.inl h, hJ v h⟩⟩
    have e2 : (J ∪ K) \ A = K := by
      ext v; simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left fun hj => h.2 (hJ v hj), fun h => ⟨Or.inr h, hK v h⟩⟩
    have hind : Indep G (J ∪ K) ↔ Indep G J ∧ Indep G K := by
      constructor
      · intro h
        exact ⟨fun a ha b hb => h a (mem_union_left _ ha) b (mem_union_left _ hb),
          fun a ha b hb => h a (mem_union_right _ ha) b (mem_union_right _ hb)⟩
      · rintro ⟨h1, h2⟩ a ha b hb hab
        rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
        · exact h1 a ha b hb hab
        · exact hK b hb (hA a (hJ a ha) b hab)
        · exact hK a ha (hA b (hJ b hb) a hab.symm)
        · exact h2 a ha b hb hab
    have w1 : wt (part A x) J = wt x J := prod_congr rfl fun v hv => by simp [part, hJ v hv]
    have w2 : wt (part Aᶜ x) K = wt x K := prod_congr rfl fun v hv => by simp [part, hK v hv]
    have w3 : wt x (J ∪ K) = wt x J * wt x K := prod_union hdis
    simp only [e1, e2, w1, w2, w3, hind, and_true]
    by_cases h1 : Indep G J <;> by_cases h2 : Indep G K <;> simp [h1, h2]
    ring

theorem split_sN (x : V → ℝ) {v : V} (hv : v ∈ A) : sN G (part A x) v = sN G x v := by
  apply sum_congr rfl
  intro u hu
  have : u ∈ A := by
    rcases mem_nb.1 hu with rfl | h
    · exact hv
    · exact hA v hv u h
  simp [part, this]

theorem compl_closed : ∀ u ∈ Aᶜ, ∀ v, G.Adj u v → v ∈ Aᶜ := by
  intro u hu v huv
  rw [mem_compl] at hu ⊢
  exact fun hv => hu (hA v hv u huv.symm)

theorem split_vbw (w x : V → ℝ) :
    vbw G w x = vbw G w (part A x) + vbw G w (part Aᶜ x) := by
  unfold vbw
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ A
  · have e1 : part A x v = x v := by simp [part, hv]
    have e2 : part Aᶜ x v = 0 := by simp [part, hv]
    rw [split_sN hA x hv, e1, e2]; ring
  · have e1 : part A x v = 0 := by simp [part, hv]
    have e2 : part Aᶜ x v = x v := by simp [part, hv]
    rw [split_sN (compl_closed hA) x (mem_compl.2 hv), e1, e2]; ring

theorem split_gw (w : V → ℝ) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    gw G w x = gw G w (part A x) + gw G w (part Aᶜ x) := by
  have hs : ∀ I : Finset V, ∑ v ∈ I, w v = ∑ v ∈ I ∩ A, w v + ∑ v ∈ I \ A, w v := fun I => by
    rw [← sum_union (disjoint_left.2 fun v h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2)]
    congr 1
    ext v; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  let s : Finset V → ℝ := fun I => ∑ v ∈ I, w v
  let o : Finset V → ℝ := fun _ => 1
  have h0 : Z G x = Z G (part A x) * Z G (part Aᶜ x) := by
    have := split_S hA x o o
    simp only [o, mul_one] at this
    exact this
  have h1 : S G x (fun _ => True) (fun I => ∑ v ∈ I, w v) =
      S G (part A x) (fun _ => True) s * Z G (part Aᶜ x) +
        Z G (part A x) * S G (part Aᶜ x) (fun _ => True) s := by
    have a1 := split_S hA x s o
    have a2 := split_S hA x o s
    rw [Z, Z, ← a1, ← a2, ← S_add]
    apply S_congr (fun _ _ => Iff.rfl)
    intro I _ _
    simp only [s, o]; rw [hs I]; ring
  have h2 : S G x (fun _ => True) (fun I => (∑ v ∈ I, w v) ^ 2) =
      S G (part A x) (fun _ => True) (fun I => s I ^ 2) * Z G (part Aᶜ x) +
        Z G (part A x) * S G (part Aᶜ x) (fun _ => True) (fun I => s I ^ 2) +
        2 * (S G (part A x) (fun _ => True) s * S G (part Aᶜ x) (fun _ => True) s) := by
    have a1 := split_S hA x (fun I => s I ^ 2) o
    have a2 := split_S hA x o (fun I => s I ^ 2)
    have a3 := split_S hA x s s
    rw [Z, Z, ← a1, ← a2, ← a3, ← S_add, ← S_const_mul, ← S_add]
    apply S_congr (fun _ _ => Iff.rfl)
    intro I _ _
    simp only [s, o]; rw [hs I]; ring
  have z1 := (Z_pos (G := G) (part_nonneg A hx)).ne'
  have z2 := (Z_pos (G := G) (part_nonneg Aᶜ hx)).ne'
  unfold gw
  rw [split_vbw hA, varf_score, varf_score, varf_score, h0, h1, h2]
  simp only [s]
  field_simp
  ring

/-- The statement passes from the two parts to the whole graph. -/
theorem split_good {w x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (h1 : Good G w (part A x))
    (h2 : Good G w (part Aᶜ x)) : Good G w x := by
  unfold Good
  rw [split_gw hA w hx]
  refine ⟨add_nonneg h1.1 h2.1, fun h0 => ?_⟩
  have r1 := h1.2 (by linarith [h1.1, h2.1])
  have r2 := h2.2 (by linarith [h1.1, h2.1])
  have pA : ∀ v, 0 < x v → v ∈ A → 0 < part A x v := fun v h hv => by simpa [part, hv] using h
  have pB : ∀ v, 0 < x v → v ∈ Aᶜ → 0 < part Aᶜ x v := fun v h hv => by
    rw [mem_compl] at hv; simpa [part, hv] using h
  constructor
  · intro u v hu hv huv
    by_cases h : u ∈ A
    · exact r1.1 u v (pA u hu h) (pA v hv (hA u h v huv)) huv
    · have h := mem_compl.2 h
      exact r2.1 u v (pB u hu h) (pB v hv (compl_closed hA u h v huv)) huv
  · intro u v t hu hv ht huv hvt hut hn
    by_cases h : u ∈ A
    · have h' := hA u h v huv
      exact r1.2 u v t (pA u hu h) (pA v hv h') (pA t ht (hA v h' t hvt)) huv hvt hut hn
    · have h := mem_compl.2 h
      have h' := compl_closed hA u h v huv
      exact r2.2 u v t (pB u hu h) (pB v hv h') (pB t ht (compl_closed hA v h' t hvt)) huv hvt
        hut hn

end split
end DaviesKangOccupancy
