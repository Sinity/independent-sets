import Statistics.Moves

/-!
# The gap for a sum of vertex weights

`gw G w x` is the variance of `∑ v ∈ I, w v` minus `∑ v, x v * w v ^ 2 / (1 + x(N[v])) ^ 2`.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]

/-- the score of an independent set, as a statistic with one coordinate. -/
def wscore (w : V → ℝ) : Finset V → Unit → ℝ := fun I _ => ∑ v ∈ I, w v

/-- the weighted benchmark. -/
def vbw (G : SimpleGraph V) (w x : V → ℝ) : ℝ := ∑ v, x v * w v ^ 2 / (1 + sN G x v) ^ 2

/-- the gap. -/
def gw (G : SimpleGraph V) (w x : V → ℝ) : ℝ := varf (wscore w) G x - vbw G w x

theorem varf_score (G : SimpleGraph V) (w x : V → ℝ) :
    varf (wscore w) G x = S G x (fun _ => True) (fun I => (∑ v ∈ I, w v) ^ 2) / Z G x -
      (S G x (fun _ => True) (fun I => ∑ v ∈ I, w v) / Z G x) ^ 2 := by
  simp [varf, mf, wscore]

/-- `sN_transport` for types in different universes. -/
theorem sN_comap {W₀ : Type*} [Fintype W₀] (G : SimpleGraph V) (g : W₀ ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range g → x v = 0) (u : W₀) :
    sN G x (g u) = sN (G.comap g) (x ∘ g) u := by
  have h : ∑ v ∈ (nb (G.comap g) u).map g, x v = ∑ v ∈ nb G (g u), x v := by
    apply sum_subset
    · intro v hv
      obtain ⟨u', hu', rfl⟩ := mem_map.1 hv
      rw [mem_nb] at hu' ⊢
      exact hu'.imp (congrArg g) id
    · intro v hv hnot
      by_contra hne
      have : v ∈ Set.range g := by
        by_contra h; exact hne (hx v h)
      obtain ⟨u', rfl⟩ := this
      apply hnot
      apply mem_map_of_mem
      rw [mem_nb] at hv ⊢
      exact hv.imp (fun h => g.injective h) id
  rw [sN, sN, ← h, sum_map]
  rfl

theorem gw_transport {W₀ : Type*} [Fintype W₀] (G : SimpleGraph V) (g : W₀ ↪ V) (w x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range g → x v = 0) :
    gw G w x = gw (G.comap g) (w ∘ g) (x ∘ g) := by
  have hv : varf (wscore w) G x = varf (wscore (w ∘ g)) (G.comap g) (x ∘ g) := by
    rw [varf_score, varf_score, Z, Z,
      Stat.S_transport G g x hx _ (fun I => (∑ v ∈ I, w v) ^ 2),
      Stat.S_transport G g x hx _ (fun I => ∑ v ∈ I, w v),
      Stat.S_transport G g x hx _ (fun _ => (1 : ℝ))]
    simp only [sum_map, Function.comp]
  rw [gw, gw, hv, vbw, vbw]
  have hs : ∑ v, x v * w v ^ 2 / (1 + sN G x v) ^ 2 =
      ∑ v ∈ univ.map g, x v * w v ^ 2 / (1 + sN G x v) ^ 2 := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv'
    rw [hx v (fun ⟨w, hw⟩ => hv' (hw ▸ mem_map_of_mem g (mem_univ w))), zero_mul, zero_div]
  rw [hs, sum_map]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [sN_comap G g x hx u]
  rfl

theorem continuous_gw (G : SimpleGraph V) (w : V → ℝ) (T : ℝ) :
    ContinuousOn (gw G w) (Stat.Kset 0 T) := by
  have hz : ∀ x ∈ Stat.Kset (V := V) 0 T, Z G x ≠ 0 := fun _ hx => (Z_pos hx.1).ne'
  have hZ : Continuous (Z G) := Stat.continuous_S G _ _
  have e : gw G w = fun x => (S G x (fun _ => True) (fun I => (∑ v ∈ I, w v) ^ 2) / Z G x -
      (S G x (fun _ => True) (fun I => ∑ v ∈ I, w v) / Z G x) ^ 2) - vbw G w x := by
    funext x; rw [gw, varf_score]
  rw [e]
  apply ContinuousOn.sub
  · exact ((Stat.continuous_S G _ _).continuousOn.div hZ.continuousOn hz).sub
      (((Stat.continuous_S G _ _).continuousOn.div hZ.continuousOn hz).pow 2)
  · change ContinuousOn (fun x => ∑ v, x v * w v ^ 2 / (1 + sN G x v) ^ 2) _
    apply continuousOn_finsetSum
    intro v _
    apply ContinuousOn.div ((continuous_apply v).mul continuous_const).continuousOn
      ((continuous_const.add (Stat.continuous_sN G v)).pow 2).continuousOn
    intro x hx
    exact pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx.1 v)).ne'

end DaviesKangOccupancy
