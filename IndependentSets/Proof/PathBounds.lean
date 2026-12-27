import IndependentSets.Proof.Definitions
open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u

def VGain : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ} {i j k : V} {a b t : ℝ},
    (∀ v, 0 < x v) → G.Adj i j → G.Adj j k → ¬ G.Adj i k → i ≠ k →
    0 < a → 0 < b → a + b = 1 → 0 < t →
    (∀ v, 0 < vshift x (vdir i j k a b) t v) →
    (∀ v, 0 < vshift x (vdir i j k a b) (-t) v) →
    0 < vb G x - vb (addEdge G i k) x ∧
    2 * t^2 * a * b * (vb G x - vb (addEdge G i k) x) <
      x i * x k * (vb G (vshift x (vdir i j k a b) t) +
        vb G (vshift x (vdir i j k a b) (-t)) - 2 * vb G x)
def VLoss : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ} {i j k : V} {a b t : ℝ},
    (∀ v, 0 < x v) → G.Adj i j → G.Adj j k → ¬ G.Adj i k → i ≠ k →
    0 < a → 0 < b → a + b = 1 → 0 < t →
    (∀ v, 0 < vshift x (vdir i j k a b) t v) →
    (∀ v, 0 < vshift x (vdir i j k a b) (-t) v) →
    a * vac G x i - vac G x j + b * vac G x k = 0 →
    ∀ L : ℝ, 0 < L → var G x - var (addEdge G i k) x ≤ L →
    x i * x k * (var G (vshift x (vdir i j k a b) t) +
        var G (vshift x (vdir i j k a b) (-t)) - 2 * var G x) ≤ 2 * t^2 * a * b * L
end DaviesKangOccupancy
