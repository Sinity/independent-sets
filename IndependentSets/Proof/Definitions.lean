import Conjectures.DaviesKangOccupancy.Perturb
open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]
def vb (G : SimpleGraph V) (x : V → ℝ) : ℝ := ∑ v, x v / (1 + sN G x v)^2
def vg (G : SimpleGraph V) (x : V → ℝ) : ℝ := var G x - vb G x
def vshift (x h : V → ℝ) (t : ℝ) : V → ℝ := fun v => x v + t * h v
def vdir (i j k : V) (a b : ℝ) : V → ℝ :=
  fun v => (if v = i then a else 0) + (if v = j then -1 else 0) + (if v = k then b else 0)
def vGood (n : ℕ) (T c : ℝ) : Prop :=
  ∀ (W : Type u) [Fintype W], Fintype.card W ≤ n → ∀ (G : SimpleGraph W) (x : W → ℝ),
    (∀ v, 0 < x v) → ∑ v, x v ≤ T → c ≤ vg G x

def VTransport : Prop :=
  ∀ {V W : Type u} [Fintype V] [Fintype W] (G : SimpleGraph V) (f : W ↪ V) (x : V → ℝ),
    (∀ v, v ∉ Set.range f → x v = 0) → vg G x = vg (G.comap f) (x ∘ f)
def VCluster : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℝ),
    (∀ v, 0 ≤ x v) → Cluster G → vg G x = 0
def VExists : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℝ),
  (∀ v, 0 < x v) → vg G x ≤ 0 → ¬ Cluster G →
  ∃ c : ℝ, c ≤ 0 ∧ vGood.{u} (Fintype.card V) (∑ v, x v) c ∧
    ∃ (W : Type u) (_ : Fintype W), Fintype.card W ≤ Fintype.card V ∧
      ∃ (H : SimpleGraph W) (y : W → ℝ), (∀ v, 0 < y v) ∧ ∑ w, y w ≤ ∑ v, x v ∧ vg H y = c ∧ ¬ Cluster H
def VTwin : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ} {T c : ℝ},
    (∀ v, 0 < x v) → ∑ v, x v ≤ T → vg G x = c → ¬ Cluster G →
    (∀ (W : Type u) [Fintype W] (H : SimpleGraph W) (y : W → ℝ),
      Fintype.card W < Fintype.card V → (∀ v, 0 < y v) → ∑ v, y v ≤ T → vg H y = c → Cluster H) →
    ∀ i j, G.Adj i j → nb G i ≠ nb G j
def VClique : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ} {T c : ℝ},
    (∀ v, 0 < x v) → ∑ v, x v ≤ T →
    (∀ y : V → ℝ, (∀ v, 0 < y v) → ∑ v, y v ≤ T → c ≤ vg G y) →
    vg G x = c → ∀ Q : Finset V, IsCliqueF G Q → ∀ h : V → ℝ,
    (∀ v, v ∉ Q → h v = 0) → ∑ v ∈ Q, h v = 0 →
    ∑ v ∈ Q, h v * Zv G x v = 0 → (∀ v, |h v| ≤ 1) →
    (∃ w, w ∉ Q ∧ sN G h w ≠ 0) → False
def VPath : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ} {T c : ℝ},
    (∀ v, 0 < x v) → ∑ v, x v ≤ T →
    (∀ y : V → ℝ, (∀ v, 0 < y v) → ∑ v, y v ≤ T → c ≤ vg G y) →
    vg G x = c → ∀ {i j k : V}, G.Adj i j → G.Adj j k → ¬ G.Adj i k → i ≠ k →
    c ≤ vg (addEdge G i k) x → ∀ {a b : ℝ}, 0 < a → 0 < b → a + b = 1 →
    a * vac G x i - vac G x j + b * vac G x k = 0 → False
def VOrdered : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ} {T c : ℝ},
    (∀ v, 0 < x v) → ∑ v, x v ≤ T →
    (∀ (H : SimpleGraph V) (y : V → ℝ), (∀ v, 0 < y v) → ∑ v, y v ≤ T → c ≤ vg H y) →
    vg G x = c → (∀ i j, G.Adj i j → nb G i ≠ nb G j) →
    (∀ i j, G.Adj i j → vac G x i ≠ vac G x j) ∧
    (∀ i j k, G.Adj i j → G.Adj j k → i ≠ k → vac G x i < vac G x j → vac G x j < vac G x k → False)
def VStrict : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ},
    (∀ v, 0 < x v) → ¬ Cluster G →
    (∀ i j, G.Adj i j → vac G x i ≠ vac G x j) →
    (∀ i j k, G.Adj i j → G.Adj j k → i ≠ k → vac G x i < vac G x j → vac G x j < vac G x k → False) →
    0 < vg G x
def VResult : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℝ),
    (∀ v, 0 < x v) → 0 ≤ vg G x ∧ (vg G x = 0 ↔ Cluster G)
end DaviesKangOccupancy
