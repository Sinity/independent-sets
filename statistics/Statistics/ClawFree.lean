import Statistics.Cyclic
import Statistics.Classification

/-!
# Claw-free graphs

`I` is a random independent set of the hard-core model on `G` with activities `x ≥ 0`, and every
vertex `v` has a real weight `w v` of either sign.

* `variance_clawFree_lower_bound`: if `G` is claw-free, the variance of `∑ v ∈ I, w v` is at least
  `∑ v, x v * w v ^ 2 / (1 + x(N[v])) ^ 2`.
* `variance_clawFree_eq_iff`: the cases of equality.
* `clawFree_iff_variance`: on a graph with a claw the inequality fails for some `x` and `w`.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u

/-! ### the induction -/

theorem good_of_equiv {V : Type u} [Fintype V] {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : V ≃ W) (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) {w x : V → ℝ}
    (h : Good H (w ∘ e.symm) (x ∘ e.symm)) : Good G w x := by
  have hG : G = H.comap e.toEmbedding := by ext u v; exact he u v
  have hgw : gw H (w ∘ e.symm) (x ∘ e.symm) = gw G w x := by
    rw [gw_transport H e.toEmbedding _ _ (fun v hv => (hv ⟨e.symm v, by simp⟩).elim), ← hG]
    congr 1 <;> funext v <;> simp
  obtain ⟨h1, h2⟩ := h
  rw [hgw] at h1 h2
  refine ⟨h1, fun h0 => ?_⟩
  obtain ⟨r1, r2⟩ := h2 h0
  constructor
  · intro u v hu hv huv
    simpa using r1 (e u) (e v) (by simpa using hu) (by simpa using hv) ((he u v).1 huv)
  · intro u v t hu hv ht huv hvt hut hn
    simpa using r2 (e u) (e v) (e t) (by simpa using hu) (by simpa using hv) (by simpa using ht)
      ((he u v).1 huv) ((he v t).1 hvt) (e.injective.ne hut) (fun h => hn ((he u t).2 h))

theorem succ_val {N : ℕ} (i : Fin (N + 1)) :
    (i + 1).val = if i.val = N then 0 else i.val + 1 := by
  rw [Fin.val_add_one]
  by_cases h : i = Fin.last N
  · simp [h]
  · have : i.val ≠ N := fun h' => h (Fin.ext h')
    simp [h, this]

theorem clawFree_cyc (M : ℕ) : HardCore.ClawFree (cyc M) := by
  intro c a b d ha hb hd hab had hbd
  exfalso
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rcases hd with h3 | h3
  · exact hab (h1.trans h2.symm)
  · exact hab (h1.trans h2.symm)
  · exact had (h1.trans h3.symm)
  · exact hbd (add_right_cancel (h2.symm.trans h3))
  · exact hbd (h2.trans h3.symm)
  · exact had (add_right_cancel (h1.symm.trans h3))
  · exact hab (add_right_cancel (h1.symm.trans h2))
  · exact hab (add_right_cancel (h1.symm.trans h2))

theorem good_all (n : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w x : V → ℝ),
    Fintype.card V = n → HardCore.ClawFree G → (∀ v, 0 < x v) → Good G w x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  -- the statement when some activity vanishes
  have IH : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V → ℝ), Fintype.card V = n →
      HardCore.ClawFree G → ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∃ v, y v = 0) → Good G w y := by
    intro V _ G w hn hG y hy ⟨v, hv⟩
    apply good_of_support G w hy
    have hlt : Fintype.card {v | 0 < y v} < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (x := v) (by simp [hv])
    exact ih _ hlt _ _ _ _ rfl (clawFree_comap _ hG) HardCore.inc_pos
  intro V _ G w x hn hG hx
  by_cases htri : ∃ p q r, G.Adj p q ∧ G.Adj q r ∧ G.Adj p r
  · obtain ⟨p, q, r, h1, h2, h3⟩ := htri
    exact triangle_rule hx (IH V G w hn hG) h1 h2 h3
  push Not at htri
  have hdeg : ∀ c a b d, G.Adj c a → G.Adj c b → G.Adj c d → a ≠ b → a ≠ d → b ≠ d → False := by
    intro c a b d ha hb hd h1 h2 h3
    rcases hG c a b d ha hb hd h1 h2 h3 with h | h | h
    · exact htri c a b ha h hb
    · exact htri c a d ha h hd
    · exact htri c b d hb h hd
  by_cases hdis : ∃ A : Finset V, A.Nonempty ∧ (∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A) ∧ A ≠ univ
  · obtain ⟨A, ⟨a, ha⟩, hA, hne⟩ := hdis
    have hb : ∃ b, b ∉ A := by
      by_contra hc
      push Not at hc
      exact hne (eq_univ_iff_forall.2 hc)
    obtain ⟨b, hb⟩ := hb
    have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
    exact split_good hA hx0
      (IH V G w hn hG _ (part_nonneg A hx0) ⟨b, by simp [part, hb]⟩)
      (IH V G w hn hG _ (part_nonneg Aᶜ hx0) ⟨a, by simp [part, ha]⟩)
  push Not at hdis
  rcases isEmpty_or_nonempty V with hV | hV
  · exact even_good (M := 0) (by decide) Function.Embedding.ofIsEmpty
      (fun u => hV.elim u) hx (IH V G w hn hG)
  obtain ⟨m, f, hf, hsurj, hchord⟩ := exists_spanning_path hdeg hdis
  choose idx hidx hfidx using hsurj
  have hinj : Function.Injective idx := fun u v h => by rw [← hfidx u, ← hfidx v, h]
  by_cases hc : 2 ≤ m ∧ G.Adj (f 0) (f m)
  · -- a cycle
    obtain ⟨hm, h0m⟩ := hc
    have hm2 : m ≠ 2 := by
      rintro rfl
      exact htri _ _ _ (hf.2 0 (by omega)) (hf.2 1 (by omega)) h0m
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 3 := ⟨m - 3, by omega⟩
    let g : V ↪ Fin (M + 3 + 1) :=
      ⟨fun v => ⟨idx v, by have := hidx v; omega⟩, fun u v h => hinj (congrArg Fin.val h)⟩
    have gv : ∀ v, (g v).val = idx v := fun _ => rfl
    have adj : ∀ u v, idx u < idx v → (G.Adj u v ↔ (cyc M).Adj (g u) (g v)) := by
      intro u v huv
      have hv := hidx v
      rw [cyc_adj, Fin.ext_iff, Fin.ext_iff, succ_val, succ_val, gv, gv]
      constructor
      · intro h
        rw [← hfidx u, ← hfidx v] at h
        rcases hchord _ _ huv hv h with h' | ⟨h1, h2⟩
        · left; rw [ite_eq_right (by omega)]; exact h'
        · right; rw [ite_eq_left h2]; exact h1
      · rintro (h | h)
        · rw [ite_eq_right (by omega)] at h
          have := hf.2 (idx u) (by omega)
          rwa [← h, hfidx, hfidx] at this
        · by_cases h1 : idx v = M + 3
          · rw [ite_eq_left h1] at h
            rw [← h, ← h1, hfidx, hfidx] at h0m
            exact h0m
          · rw [ite_eq_right h1] at h; omega
    have hg : ∀ u v, G.Adj u v ↔ (cyc M).Adj (g u) (g v) := by
      intro u v
      rcases lt_trichotomy (idx u) (idx v) with h | h | h
      · exact adj u v h
      · have := hinj h; subst this
        exact ⟨fun h => (G.irrefl h).elim, fun h => ((cyc M).irrefl h).elim⟩
      · rw [G.adj_comm, (cyc M).adj_comm]; exact adj v u h
    rcases Nat.even_or_odd (M + 3 + 1) with hpar | hpar
    · exact even_good hpar g hg hx (IH V G w hn hG)
    · have hsur : Function.Surjective g := by
        intro i
        refine ⟨f i.val, Fin.ext ?_⟩
        have hi := i.isLt
        exact hf.1 _ (hidx _) _ (by omega) (hfidx _)
      let e : V ≃ Fin (M + 3 + 1) := Equiv.ofBijective g ⟨g.injective, hsur⟩
      have hcard : Fintype.card (Fin (M + 3 + 1)) = n := by rw [← hn]; exact (Fintype.card_congr e).symm
      refine good_of_equiv (H := cyc M) e hg ?_
      refine odd_good hpar (fun v => hx _) (IH _ _ _ hcard (clawFree_cyc M)) fun i y hy => ?_
      exact triangle_rule hy (IH _ _ _ hcard (clawFree_chord i))
        (p := i) (q := i + 1) (r := i + 1 + 1) (Or.inl (Or.inl rfl)) (Or.inl (Or.inl rfl))
        (Or.inr ⟨ne_add_two i, Or.inl ⟨rfl, rfl⟩⟩)
  · -- a path, placed on a longer even cycle
    have hstep : ∀ u v, idx u < idx v → (G.Adj u v ↔ idx v = idx u + 1) := by
      intro u v huv
      have hv := hidx v
      constructor
      · intro h
        rw [← hfidx u, ← hfidx v] at h
        rcases hchord _ _ huv hv h with h' | ⟨h1, h2⟩
        · exact h'
        · by_contra h3
          rw [h1, h2] at h
          exact hc ⟨by omega, h⟩
      · intro h
        have := hf.2 (idx u) (by omega)
        rwa [← h, hfidx, hfidx] at this
    let g : V ↪ Fin (2 * m + 3 + 1) :=
      ⟨fun v => ⟨idx v, by have := hidx v; omega⟩, fun u v h => hinj (congrArg Fin.val h)⟩
    have gv : ∀ v, (g v).val = idx v := fun _ => rfl
    have adj : ∀ u v, idx u < idx v → (G.Adj u v ↔ (cyc (2 * m)).Adj (g u) (g v)) := by
      intro u v huv
      have hv := hidx v
      rw [hstep u v huv, cyc_adj, Fin.ext_iff, Fin.ext_iff, succ_val, succ_val, gv, gv,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    refine even_good (M := 2 * m) ⟨m + 2, by ring⟩ g ?_ hx (IH V G w hn hG)
    intro u v
    rcases lt_trichotomy (idx u) (idx v) with h | h | h
    · exact adj u v h
    · have := hinj h; subst this
      exact ⟨fun h => (G.irrefl h).elim, fun h => ((cyc _).irrefl h).elim⟩
    · rw [G.adj_comm, (cyc (2 * m)).adj_comm]; exact adj v u h

/-- The inequality with its equality rule, for all activities. -/
theorem good_clawFree {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : HardCore.ClawFree G)
    (w : V → ℝ) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : Good G w x := by
  apply good_of_support G w hx
  let e := Fintype.equivFin {v | 0 < x v}
  let H := (G.comap (HardCore.inc x)).comap e.symm
  refine good_of_equiv (H := H) e (fun u v => by simp [H]) ?_
  exact good_all _ _ H _ _ rfl
    (clawFree_comap e.symm.toEmbedding (clawFree_comap (HardCore.inc x) hG)) (fun v => (e.symm v).2)

/-! ### the converse for equality -/

theorem eq_of_rule_pos {V : Type u} [Fintype V] {G : SimpleGraph V} {w x : V → ℝ}
    (hx : ∀ v, 0 < x v) (h : Rule G w x) : gw G w x = 0 := by
  have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
  have hZ := (Z_pos (G := G) hx0).ne'
  let f : Finset V → ℝ := fun I => ∑ u ∈ I, w u
  -- the neighborhood of a vertex with nonzero weight is a component
  have nbr : ∀ v, w v ≠ 0 → ∀ u ∈ nb G v, w u = w v ∧ nb G u = nb G v := by
    intro v hv u hu
    rcases mem_nb.1 hu with rfl | hvu
    · exact ⟨rfl, rfl⟩
    have hwu : w u = w v := (h.1 v u (hx v) (hx u) hvu).symm
    refine ⟨hwu, ?_⟩
    ext t
    rw [mem_nb, mem_nb]
    constructor
    · rintro (rfl | hut)
      · exact Or.inr hvu
      · by_cases htv : t = v
        · exact Or.inl htv
        · right
          by_contra hn
          exact hv (by rw [← hwu]; exact h.2 v u t (hx _) (hx _) (hx _) hvu hut (Ne.symm htv) hn)
    · rintro (rfl | hvt)
      · exact Or.inr hvu.symm
      · by_cases htu : t = u
        · exact Or.inl htu
        · right
          by_contra hn
          exact hv (h.2 u v t (hx _) (hx _) (hx _) hvu.symm hvt (Ne.symm htu) hn)
  have ins : ∀ v, S G x (fun J => Disjoint J (nb G v)) (fun J => f (insert v J)) =
      S G x (fun J => Disjoint J (nb G v)) f + w v * Zv G x v := by
    intro v
    rw [Zv, ← S_const_mul, ← S_add]
    apply S_congr (fun _ _ => Iff.rfl)
    intro J _ hJ
    have : v ∉ J := fun h => disjoint_left.1 hJ h (self_mem_nb G v)
    simp only [f]
    rw [sum_insert this]; ring
  have clq : ∀ v, w v ≠ 0 → IsCliqueF G (nb G v) := by
    intro v hv a ha b hb hab
    have : b ∈ nb G a := by rw [(nbr v hv a ha).2]; exact hb
    exact (mem_nb.1 this).resolve_left (Ne.symm hab)
  have dec : ∀ v, w v ≠ 0 →
      Z G x = (1 + sN G x v) * Zv G x v ∧
      S G x (fun _ => True) f = (1 + sN G x v) * S G x (fun J => Disjoint J (nb G v)) f +
        sN G x v * (w v * Zv G x v) := by
    intro v hv
    have gen : ∀ φ : Finset V → ℝ, S G x (fun _ => True) φ =
        S G x (fun J => Disjoint J (nb G v)) φ +
          ∑ u ∈ nb G v, x u * S G x (fun J => Disjoint J (nb G u)) (fun J => φ (insert u J)) := by
      intro φ
      have := S_clique_decomp G x φ (nb G v) (clq v hv) (fun _ => True)
      simpa only [true_and, and_true] using this
    constructor
    · rw [Z, gen]
      have : ∀ u ∈ nb G v, x u * S G x (fun J => Disjoint J (nb G u)) (fun _ => 1) =
          x u * Zv G x v := fun u hu => by rw [(nbr v hv u hu).2]; rfl
      rw [sum_congr rfl this, ← sum_mul, sN, Zv]; ring
    · rw [gen]
      have : ∀ u ∈ nb G v, x u * S G x (fun J => Disjoint J (nb G u)) (fun J => f (insert u J)) =
          x u * (S G x (fun J => Disjoint J (nb G v)) f + w v * Zv G x v) := fun u hu => by
        rw [ins u, (nbr v hv u hu).1, Zv, (nbr v hv u hu).2]; rfl
      rw [sum_congr rfl this, ← sum_mul, sN]; ring
  have pos : ∀ v, 0 < 1 + sN G x v := fun v =>
    add_pos_of_pos_of_nonneg one_pos (sN_nonneg (G := G) hx0 v)
  have mem : ∀ (v : V) (φ : Finset V → ℝ),
      S G x (fun _ => True) (fun I => if v ∈ I then φ I else 0) =
        x v * S G x (fun J => Disjoint J (nb G v)) (fun J => φ (insert v J)) := by
    intro v φ
    have h1 := S_ite G x (fun _ => True) (fun I => v ∈ I) φ
    have h2 := S_insert G x (fun _ => True) φ v
    refine (S_congr (fun _ _ => Iff.rfl) (fun I _ _ => ?_)).trans (h1.trans (h2.trans ?_))
    · by_cases h : v ∈ I <;> simp [h]
    · simp only [and_true]
  set F := S G x (fun _ => True) f with hF
  have m1 : F = ∑ v, w v * (x v * Zv G x v) := by
    have : ∀ I : Finset V, f I = ∑ v, w v * (if v ∈ I then (1 : ℝ) else 0) := by
      intro I; simp [f, sum_ite_mem]
    rw [hF, S_congr (fun _ _ => Iff.rfl) (fun I _ _ => this I), S_sum]
    apply sum_congr rfl
    intro v _
    rw [S_const_mul, mem v (fun _ => 1)]; rfl
  have m2 : S G x (fun _ => True) (fun I => f I ^ 2) =
      ∑ v, w v * (x v * (S G x (fun J => Disjoint J (nb G v)) f + w v * Zv G x v)) := by
    have : ∀ I : Finset V, f I ^ 2 = ∑ v, w v * (if v ∈ I then f I else 0) := by
      intro I
      have e : f I ^ 2 = (∑ v ∈ I, w v) * f I := by rw [sq]
      rw [e, sum_mul]
      simp [sum_ite_mem]
    rw [S_congr (fun _ _ => Iff.rfl) (fun I _ _ => this I), S_sum]
    apply sum_congr rfl
    intro v _
    rw [S_const_mul, mem v f, ins v]
  have term : ∀ v, w v * (x v * (S G x (fun J => Disjoint J (nb G v)) f + w v * Zv G x v)) =
      F / Z G x * (w v * (x v * Zv G x v)) + Z G x * (x v * w v ^ 2 / (1 + sN G x v) ^ 2) := by
    intro v
    by_cases hv : w v = 0
    · rw [hv]; ring
    · obtain ⟨d1, d2⟩ := dec v hv
      have hp := (pos v).ne'
      have hzv : Zv G x v ≠ 0 := fun h0 => hZ (by rw [d1, h0, mul_zero])
      rw [d2, d1]
      field_simp
      ring
  have hq : S G x (fun _ => True) (fun I => f I ^ 2) = F / Z G x * F + Z G x * vbw G w x := by
    rw [m2, sum_congr rfl (fun v _ => term v), sum_add_distrib, ← mul_sum, ← mul_sum, ← m1]
    rfl
  rw [gw, varf_score]
  change S G x (fun _ => True) (fun I => f I ^ 2) / Z G x - (F / Z G x) ^ 2 - vbw G w x = 0
  rw [hq]
  field_simp
  ring

theorem gw_eq_zero_iff {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : HardCore.ClawFree G)
    (w : V → ℝ) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : gw G w x = 0 ↔ Rule G w x := by
  refine ⟨(good_clawFree hG w hx).2, fun h => ?_⟩
  rw [gw_transport G (HardCore.inc x) w x (HardCore.off_support hx)]
  exact eq_of_rule_pos HardCore.inc_pos
    ⟨fun u v hu hv huv => h.1 u v hu hv huv, fun u v t hu hv ht huv hvt hut hn =>
      h.2 u v t hu hv ht huv hvt (fun h' => hut (Subtype.ext h')) hn⟩

end DaviesKangOccupancy

/-! ### the statements for the hard-core model -/

open DaviesKangOccupancy
namespace HardCore
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {x : V → ℝ}

theorem varianceScore_eq_varf (hx : ∀ v, 0 ≤ x v) (w : V → ℝ) :
    varianceScore G x w = varf (wscore w) G x := by
  rw [← varianceStat_eq G hx]
  simp only [varianceScore, varianceStat, wscore, univ_unique, sum_const, card_singleton, one_smul]
  rfl

/-- **Claw-free graphs, inequality.** The weights may have either sign. -/
theorem variance_clawFree_lower_bound (hG : ClawFree G) (hx : ∀ v, 0 ≤ x v) (w : V → ℝ) :
    ∑ v, x v * w v ^ 2 / (1 + closedSum G x v) ^ 2 ≤ varianceScore G x w := by
  have h := (good_clawFree hG w hx).1
  rw [gw, vbw, sub_nonneg] at h
  rw [varianceScore_eq_varf hx]
  simpa only [closedSum_eq] using h

/-- **Claw-free graphs, equality.** Vertices of activity zero play no role. On the others, `w` is
constant on every component, and if it is not zero there, the component is complete. -/
theorem variance_clawFree_eq_iff (hG : ClawFree G) (hx : ∀ v, 0 ≤ x v) (w : V → ℝ) :
    varianceScore G x w = ∑ v, x v * w v ^ 2 / (1 + closedSum G x v) ^ 2 ↔
      ∀ u v : {v | 0 < x v}, (G.induce {v | 0 < x v}).Reachable u v →
        w u = w v ∧ (w u ≠ 0 → u ≠ v → G.Adj u v) := by
  have h := gw_eq_zero_iff hG w hx
  rw [gw, vbw, sub_eq_zero] at h
  rw [varianceScore_eq_varf hx]
  simp only [closedSum_eq]
  rw [h]
  constructor
  · rintro ⟨r1, r2⟩ u v ⟨p⟩
    induction p with
    | nil => exact ⟨rfl, fun _ h => (h rfl).elim⟩
    | @cons u a v hadj p ih =>
      have hua : w u = w a := r1 u a u.2 a.2 hadj
      refine ⟨hua.trans ih.1, fun hw huv => ?_⟩
      by_cases hav : a = v
      · subst hav; exact hadj
      · by_contra hn
        have := r2 u a v u.2 a.2 v.2 hadj (ih.2 (by rwa [← hua]) hav)
          (fun h => huv (Subtype.ext h)) hn
        exact hw (hua.trans this)
  · intro H
    have adj : ∀ (u v : V) (hu : 0 < x u) (hv : 0 < x v), G.Adj u v →
        (G.induce {v | 0 < x v}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := fun u v hu hv huv =>
      SimpleGraph.Adj.reachable (by simpa using huv)
    constructor
    · intro u v hu hv huv
      exact (H ⟨u, hu⟩ ⟨v, hv⟩ (adj u v hu hv huv)).1
    · intro u v t hu hv ht huv hvt hut hn
      by_contra hw
      have h1 := (H ⟨u, hu⟩ ⟨v, hv⟩ (adj u v hu hv huv)).1
      have h2 := (H ⟨u, hu⟩ ⟨t, ht⟩ ((adj u v hu hv huv).trans (adj v t hv ht hvt))).2
      exact hn (h2 (by rw [h1]; exact hw) (fun h => hut (congrArg Subtype.val h)))

/-- **Characterization.** The inequality holds for all activities and all real weights exactly on
claw-free graphs. -/
theorem clawFree_iff_variance :
    ClawFree G ↔ ∀ x w : V → ℝ, (∀ v, 0 ≤ x v) →
      ∑ v, x v * w v ^ 2 / (1 + closedSum G x v) ^ 2 ≤ varianceScore G x w := by
  refine ⟨fun hG x w hx => variance_clawFree_lower_bound hG hx w, fun h => ?_⟩
  by_contra hG
  obtain ⟨x, w, hx, -, hlt⟩ := claw_counterexample G hG
  exact absurd hlt (not_lt.2 (h x w hx))

end HardCore
