import IndependentSets.Proof.Definitions
import Conjectures.DaviesKangOccupancy.Variance

/- Uses Cinna Davis & OpenAI Codex's MIT-licensed DaviesKangOccupancy
   (Basic.cluster_occ_eq and the two scaling derivatives in Variance). -/
open Finset
open scoped Classical
namespace DaviesKangOccupancy
universe u

/-- On a cluster graph the mean identity persists near scale one,
so its two sides have the same derivative there. -/
theorem vt_cluster : VCluster.{u} := by
  intro V _ G x hx hG
  unfold vg vb
  apply sub_eq_zero.mpr
  apply (hasDerivAt_occ_scale (G := G) hx).unique
  apply (hasDerivAt_bnd_scale (G := G) hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with t ht
  exact cluster_occ_eq hG (x := fun v => t * x v) (fun v => mul_nonneg (le_of_lt (show 0 < t from ht)) (hx v))


-- A clique with one zero activity and one positive activity.
example : vg (⊤ : SimpleGraph (Fin 2)) (fun v => if v = 0 then 0 else 1) = 0 := by
  apply vt_cluster
  · intro v
    split <;> simp
  · intro i j k _ _ hik
    exact hik

end DaviesKangOccupancy
