/-
Adapted from the Davies-Kang occupancy proofs by Cinna Davis and OpenAI Codex
(1337isnot1337/solved-conjectures at 7321bdbfad2d8114b73205d94ea99c337c31c0aa, MIT license,
see LICENSE.upstream in the repository root) and from this repository's variance proof.
-/
import Statistics.Local
import Mathlib.Topology.Order.Compact
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Twins, deletion of zero activities, and compactness
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V] {ι : Type} [Fintype ι]
namespace Stat

/-! ### adjacent twins -/

section twins
variable {G : SimpleGraph V} {i j : V}

/-- the map identifying `j` with `i`. -/
def tw (i j : V) (u : V) : V := if u = j then i else u

omit [Fintype V] in
theorem tw_ne (hij : i ≠ j) (u : V) : tw i j u ≠ j := by
  unfold tw; split_ifs with h
  · exact hij
  · exact h

theorem twin_adj (_hij : G.Adj i j) (hnb : nb G i = nb G j) {b : V} (hbi : b ≠ i) (hbj : b ≠ j) :
    G.Adj j b ↔ G.Adj i b := by
  have := congrArg (fun s => b ∈ s) hnb
  simp only [mem_nb, eq_iff_iff, hbi, hbj, false_or] at this
  exact this.symm

theorem tw_adj (hij : G.Adj i j) (hnb : nb G i = nb G j) {a b : V} (hab : tw i j a ≠ tw i j b) :
    G.Adj a b ↔ G.Adj (tw i j a) (tw i j b) := by
  unfold tw at hab ⊢
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp only [ha, hb, ite_true, ite_false] at hab ⊢
  · exact (hab rfl).elim
  · subst ha; exact twin_adj hij hnb (Ne.symm hab) hb
  · subst hb
    rw [G.adj_comm, twin_adj hij hnb hab ha, G.adj_comm]

theorem cluster_of_twin (hij : G.Adj i j) (hnb : nb G i = nb G j)
    (hC : Cluster (G.comap (Function.Embedding.subtype (fun v => v ≠ j)))) : Cluster G := by
  have hne : i ≠ j := G.ne_of_adj hij
  have key : ∀ {b}, b ≠ i → b ≠ j → (G.Adj j b ↔ G.Adj i b) :=
    fun hbi hbj => twin_adj hij hnb hbi hbj
  intro u v w huv hvw huw
  have pair : ∀ a b, tw i j a = tw i j b → a ≠ b → (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    intro a b h hab
    unfold tw at h
    by_cases ha : a = j <;> by_cases hb : b = j <;> simp only [ha, hb, ite_true, ite_false] at h
    · exact (hab (ha.trans hb.symm)).elim
    · exact Or.inr ⟨ha, h.symm⟩
    · exact Or.inl ⟨h, hb⟩
    · exact (hab h).elim
  by_cases h1 : tw i j u = tw i j w
  · rcases pair u w h1 huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hij
    · exact hij.symm
  by_cases h2 : tw i j u = tw i j v
  · have hwu : w ≠ u := Ne.symm huw
    have hwv : w ≠ v := (G.ne_of_adj hvw).symm
    rcases pair u v h2 (G.ne_of_adj huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (key hwu hwv).1 hvw
    · exact (key hwv hwu).2 hvw
  by_cases h3 : tw i j v = tw i j w
  · have hu1 : u ≠ v := G.ne_of_adj huv
    rcases pair v w h3 (G.ne_of_adj hvw) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [G.adj_comm] at huv ⊢; exact (key hu1 huw).2 huv
    · rw [G.adj_comm] at huv ⊢; exact (key huw hu1).1 huv
  have a1 := (tw_adj hij hnb h2).1 huv
  have a2 := (tw_adj hij hnb h3).1 hvw
  have := hC ⟨tw i j u, tw_ne hne u⟩ ⟨tw i j v, tw_ne hne v⟩ ⟨tw i j w, tw_ne hne w⟩ a1 a2
    (fun h => h1 (congrArg Subtype.val h))
  exact (tw_adj hij hnb h1).2 this

end twins

/-- Moving activity between adjacent twins cannot raise the average gap. -/
theorem twin_slide (f : Finset V → ι → ℝ) {G : SimpleGraph V} (x : V → ℝ) {i j : V}
    (hij : G.Adj i j) (hnb : nb G i = nb G j) (t : ℝ) :
    vgf f G (vshift x (vdir i j j 1 0) t) + vgf f G (vshift x (vdir i j j 1 0) (-t)) ≤
      2 * vgf f G x := by
  have hne := G.ne_of_adj hij
  have hs : ∀ w, sN G (vdir i j j 1 0) w = 0 := by
    intro w
    have hiff : i ∈ nb G w ↔ j ∈ nb G w := by
      rw [mem_nb_comm (u := i), mem_nb_comm (u := j), hnb]
    rw [sN_vdir]
    by_cases h : j ∈ nb G w <;> simp [h, hiff]
  have hv := VCliqueProof_var (x := x) (h := vdir i j j 1 0) f {i, j} (G := G)
    (by
      intro u hu v hv huv
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hij
      · exact hij.symm
      · exact (huv rfl).elim)
    (by
      intro v hv
      simp only [mem_insert, mem_singleton, not_or] at hv
      simp [vdir, hv.1, hv.2])
    (by
      have : Zv G x i = Zv G x j := by unfold Zv; rw [hnb]
      rw [sum_pair hne]; simp [vdir, hne, hne.symm, this]) t
  have hb : vb G (vshift x (vdir i j j 1 0) t) + vb G (vshift x (vdir i j j 1 0) (-t)) =
      2 * vb G x := by
    unfold vb vshift
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro w _
    rw [sN_lin, sN_lin, hs]
    simp only [mul_zero, add_zero]
    ring
  unfold vgf
  linarith only [hv, hb]

/-! ### deleting vertices of zero activity -/

section transport
variable {W : Type*} [Fintype W] {W₀ : Type u} [Fintype W₀]

omit [Fintype ι] in
theorem S_transport (G : SimpleGraph V) (f : W ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range f → x v = 0) (P : Finset V → Prop) (φ : Finset V → ℝ) :
    S G x P (fun I => φ I) =
      S (G.comap f) (x ∘ f) (fun J => P (J.map f)) (fun J => φ (J.map f)) := by
  rw [S_def, S_def]
  have hind : ∀ J : Finset W, Indep (G.comap f) J ↔ Indep G (J.map f) := by
    intro J
    constructor
    · intro hJ a ha b hb hab
      rw [mem_map] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact hJ a' ha' b' hb' (by simpa using hab)
    · intro hJ a ha b hb hab
      exact hJ (f a) (mem_map_of_mem f ha) (f b) (mem_map_of_mem f hb) (by simpa using hab)
  have e1 : ∀ J : Finset W,
      (if Indep (G.comap f) J ∧ P (J.map f) then wt (x ∘ f) J * φ (J.map f) else 0)
      = (fun I => if Indep G I ∧ P I then wt x I * φ I else 0) (J.map f) := by
    intro J
    by_cases h : Indep (G.comap f) J
    · have h' := (hind J).1 h
      by_cases hp : P (J.map f)
      · simp [h, h', hp, wt, prod_map]
      · simp [h, h', hp]
    · have h' : ¬ Indep G (J.map f) := fun h'' => h ((hind J).2 h'')
      simp [h, h']
  rw [sum_congr rfl (fun J _ => e1 J)]
  rw [← sum_image (s := univ) (g := fun J : Finset W => J.map f)
    (f := fun I => if Indep G I ∧ P I then wt x I * φ I else 0)
    (fun J _ J' _ h => Finset.map_injective f h)]
  symm
  apply sum_subset (subset_univ _)
  intro I _ hnot
  by_cases hall : ∀ v ∈ I, v ∈ Set.range f
  · exfalso
    apply hnot
    have hsub : I ⊆ univ.map f := by
      intro v hv
      obtain ⟨w, rfl⟩ := hall v hv
      exact mem_map_of_mem f (mem_univ w)
    obtain ⟨J, _, rfl⟩ := subset_map_iff.1 hsub
    exact mem_image_of_mem _ (mem_univ J)
  · push Not at hall
    obtain ⟨v, hv, hvr⟩ := hall
    rw [wt, prod_eq_zero hv (hx v hvr)]
    simp

theorem vgf_transport (G : SimpleGraph V) (g : W₀ ↪ V) (x : V → ℝ)
    (hx : ∀ v, v ∉ Set.range g → x v = 0) (f : Finset V → ι → ℝ) :
    vgf f G x = vgf (fun J => f (J.map g)) (G.comap g) (x ∘ g) := by
  have hv : varf f G x = varf (fun J => f (J.map g)) (G.comap g) (x ∘ g) := by
    unfold varf mf Z
    apply sum_congr rfl
    intro c _
    rw [S_transport G g x hx _ (fun I => (f I c)^2), S_transport G g x hx _ (fun I => f I c),
      S_transport G g x hx _ (fun _ => (1 : ℝ))]
  rw [vgf, vgf, hv, vb, vb]
  have hs : ∑ v, x v / (1 + sN G x v)^2 = ∑ v ∈ univ.map g, x v / (1 + sN G x v)^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv'
    rw [hx v (fun ⟨w, hw⟩ => hv' (hw ▸ mem_map_of_mem g (mem_univ w))), zero_div]
  rw [hs, sum_map]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [sN_transport G g x hx w]
  rfl

omit [Fintype V] [Fintype W₀] in
theorem inc_comap {f : Finset V → ι → ℝ} {e : V → ι → ℝ} {G : SimpleGraph V} (g : W₀ ↪ V)
    (hf : Inc f e G) : Inc (fun J => f (J.map g)) (fun w => e (g w)) (G.comap g) := by
  intro v J hv hJ
  have h := hf (g v) (J.map g) (by simpa using hv) (by
    intro a ha b hb hab
    rw [← map_insert, mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact hJ a' ha' b' hb' (by simpa using hab))
  simpa [map_insert] using h

end transport

theorem inc_addEdge {f : Finset V → ι → ℝ} {e : V → ι → ℝ} {G : SimpleGraph V} {i k : V}
    (hik : i ≠ k) (hf : Inc f e G) : Inc f e (addEdge G i k) :=
  fun v J hv hJ => hf v J hv ((indep_addEdge hik _).1 hJ).1

/-! ### compactness -/

omit [Fintype ι] in
theorem continuous_S (G : SimpleGraph V) (P : Finset V → Prop) (f : Finset V → ℝ) :
    Continuous fun x : V → ℝ => S G x P f := by
  unfold S wt
  fun_prop

theorem continuous_sN (G : SimpleGraph V) (v : V) : Continuous fun x : V → ℝ => sN G x v := by
  unfold sN; fun_prop

def Kset (δ T : ℝ) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ δ ≤ ∑ v, x v ∧ ∑ v, x v ≤ T}

theorem isCompact_Kset (δ T : ℝ) : IsCompact (Kset (V := V) δ T) := by
  have hsum : Continuous fun x : V → ℝ => ∑ v, x v := by fun_prop
  have hcl : IsClosed (Kset (V := V) δ T) := by
    have h1 : IsClosed {x : V → ℝ | ∀ v, 0 ≤ x v} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    exact h1.inter ((isClosed_le continuous_const hsum).inter (isClosed_le hsum continuous_const))
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => T)) hcl
  intro x ⟨h0, _, hT⟩
  refine ⟨fun v => h0 v, fun v => ?_⟩
  exact le_trans (single_le_sum (fun w _ => h0 w) (mem_univ v)) hT

theorem continuous_gap (f : Finset V → ι → ℝ) (G : SimpleGraph V) (T : ℝ) :
    ContinuousOn (vgf f G) (Kset 0 T) := by
  have hz : ∀ x ∈ Kset (V := V) 0 T, Z G x ≠ 0 :=
    fun _ hx => (Z_pos hx.1).ne'
  have hZ : Continuous (Z G) := continuous_S G _ _
  unfold vgf varf mf vb
  apply ContinuousOn.sub
  · apply continuousOn_finsetSum
    intro c _
    exact ((continuous_S G _ _).continuousOn.div hZ.continuousOn hz).sub
      (((continuous_S G _ _).continuousOn.div hZ.continuousOn hz).pow 2)
  · apply continuousOn_finsetSum
    intro v _
    apply ContinuousOn.div (continuous_apply v).continuousOn
      ((continuous_const.add (continuous_sN G v)).pow 2).continuousOn
    intro x hx
    exact pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx.1 v)).ne'

/-! ### sliding all activity off one of two twins -/

omit [Fintype V] in
theorem slide_zero (x : V → ℝ) {i j : V} (hne : i ≠ j) :
    vshift x (vdir i j j 1 0) (x j) j = 0 := by simp [vshift, vdir, hne.symm]

omit [Fintype V] in
theorem slide_other (x : V → ℝ) {i j : V} (hx : ∀ v, 0 < x v) (v : V) (hv : v ≠ j) :
    0 < vshift x (vdir i j j 1 0) (x j) v := by
  by_cases h : v = i
  · subst h; simp [vshift, vdir, hv]; exact add_pos (hx v) (hx j)
  · simp [vshift, vdir, hv, h, hx v]

omit [Fintype V] in
theorem slide_back (x : V → ℝ) {i j : V} (hne : i ≠ j) (hx : ∀ v, 0 < x v) (hle : x j ≤ x i)
    (v : V) : 0 ≤ vshift x (vdir i j j 1 0) (-x j) v := by
  by_cases h : v = i
  · subst h; simp [vshift, vdir, hne]; exact hle
  · by_cases h' : v = j
    · subst h'; simp [vshift, vdir, h]; linarith [hx v]
    · simp [vshift, vdir, h, h', (hx v).le]

theorem slide_sum (x : V → ℝ) {i j : V} (t : ℝ) :
    ∑ v, vshift x (vdir i j j 1 0) t v = ∑ v, x v := by
  have hz : ∑ v, vdir i j j 1 0 v = 0 := by simp [vdir, sum_add_distrib]
  unfold vshift
  rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]

end Stat
end DaviesKangOccupancy
