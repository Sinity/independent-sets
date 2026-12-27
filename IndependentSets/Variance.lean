/- Degree-sequence lower bound for hard-core size variance. See the accompanying note for attribution and scope. -/
import IndependentSets.Proof.Transport
import IndependentSets.Proof.Cliques
import IndependentSets.Proof.Minimum
import IndependentSets.Proof.Twins
import IndependentSets.Proof.CliqueShift
import IndependentSets.Proof.Benchmark
import IndependentSets.Proof.VarianceLoss
import IndependentSets.Proof.OpenPath
import IndependentSets.Proof.Ordering
import IndependentSets.Proof.Strictness
import IndependentSets.Proof.Assembly
namespace DaviesKangOccupancy
universe u
theorem variance_positive : VResult.{u} :=
  vt_result vt_cluster (vt_min vt_transport vt_cluster) (vt_twin vt_transport)
    (vt_ordered vt_clique (vt_path vt_gain vt_loss)) vt_strict
open Finset
open scoped Classical
variable {V : Type u} [Fintype V]
/-- Common activity. Equality means that each connected component is complete. -/
theorem variance_common [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : 0 < lam) :
    let A := univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
    let z := ∑ I ∈ A, lam ^ I.card
    let m := (∑ I ∈ A, (I.card : ℝ) * lam ^ I.card) / z
    let variance := (∑ I ∈ A, (I.card : ℝ)^2 * lam ^ I.card) / z - m^2
    let bound := ∑ v, lam / (1 + ((G.degree v : ℝ) + 1) * lam)^2
    bound ≤ variance ∧ (variance = bound ↔ ∀ u v, G.Reachable u v → u ≠ v → G.Adj u v) :=
  vt_common variance_positive G hlam

/-- Nonnegative vertex activities. Restrict to the positive support to characterize equality. -/
theorem variance_weighted (G : SimpleGraph V) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    let A := univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V))
    let z := ∑ I ∈ A, ∏ i ∈ I, x i
    let m := (∑ I ∈ A, (I.card : ℝ) * ∏ i ∈ I, x i) / z
    let variance := (∑ I ∈ A, (I.card : ℝ)^2 * ∏ i ∈ I, x i) / z - m^2
    let bound := ∑ v, x v / (1 + (x v + ∑ u ∈ G.neighborFinset v, x u))^2
    let H := G.induce {v | 0 < x v}
    bound ≤ variance ∧ (variance = bound ↔ ∀ u v, H.Reachable u v → u ≠ v → H.Adj u v) :=
  vt_weighted variance_positive vt_transport G x hx
end DaviesKangOccupancy
