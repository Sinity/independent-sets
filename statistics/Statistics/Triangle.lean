import Statistics.WeightedMoves

/-!
# Graphs with a triangle

`Rule G w x` is the condition for equality: on the graph induced by the positive activities, `w`
agrees along edges and vanishes at the middle vertex of every induced path with three vertices.
So `w` is constant on complete components and zero on all other components.

`clique_rule`: if the inequality with this rule is known whenever some activity is zero, then it
holds at `x > 0` as soon as some clique carries a nonzero direction with `∑ h = ∑ h Z_v = 0`. By
counting dimensions every triangle does (`triangle_rule`).
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u
variable {V : Type u} [Fintype V]

/-- The condition for equality, in local form. -/
def Rule (G : SimpleGraph V) (w x : V → ℝ) : Prop :=
  (∀ u v, 0 < x u → 0 < x v → G.Adj u v → w u = w v) ∧
  ∀ u v t, 0 < x u → 0 < x v → 0 < x t → G.Adj u v → G.Adj v t → u ≠ t → ¬ G.Adj u t → w v = 0

/-- The inequality together with its equality rule. -/
def Good (G : SimpleGraph V) (w x : V → ℝ) : Prop := 0 ≤ gw G w x ∧ (gw G w x = 0 → Rule G w x)

omit [Fintype V] in
theorem exists_endpoint [Finite V] {x h : V → ℝ} (hx : ∀ v, 0 < x v) (hn : ∃ v, h v < 0) :
    ∃ s : ℝ, 0 < s ∧ (∀ v, 0 ≤ vshift x h s v) ∧ ∃ v, vshift x h s v = 0 := by
  have := Fintype.ofFinite V
  obtain ⟨v₀, hv₀⟩ := hn
  obtain ⟨m, hm, hmin⟩ := exists_min_image (univ.filter fun v => h v < 0) (fun v => x v / -h v)
    ⟨v₀, by simp [hv₀]⟩
  have hm' : h m < 0 := (mem_filter.1 hm).2
  have hs : 0 < x m / -h m := div_pos (hx m) (neg_pos.2 hm')
  refine ⟨x m / -h m, hs, fun v => ?_, m, ?_⟩
  · unfold vshift
    by_cases hv : h v < 0
    · have h1 := hmin v (by simp [hv])
      rw [le_div_iff₀ (neg_pos.2 hv)] at h1
      linarith
    · have := mul_nonneg hs.le (not_lt.1 hv)
      linarith [hx v]
  · unfold vshift
    have := hm'.ne
    field_simp
    ring

section
variable {G : SimpleGraph V} {w x h : V → ℝ} {Q : Finset V}

/-- Moving along a clique direction to the first zeros on both sides. -/
theorem segment (hx : ∀ v, 0 < x v)
    (IH : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∃ v, y v = 0) → Good G w y)
    (hQ : IsCliqueF G Q) (hsupp : ∀ v, v ∉ Q → h v = 0) (hne : ∃ v, h v ≠ 0)
    (hsum : ∑ v ∈ Q, h v = 0) (hZ : ∑ v ∈ Q, h v * Zv G x v = 0) :
    0 ≤ gw G w x ∧ (gw G w x = 0 → ∃ y z, Rule G w y ∧ Rule G w z ∧
      (∀ v, 0 ≤ h v → 0 < y v) ∧ (∀ v, h v ≤ 0 → 0 < z v) ∧
      (∑ v ∈ Q, h v * Ev G x v (fun I => ∑ u ∈ I, w u) = 0) ∧
      ∀ v, v ∉ Q → w v ≠ 0 → sN G h v = 0) := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hv₀Q : v₀ ∈ Q := by by_contra h'; exact hv₀ (hsupp _ h')
  have hneg : ∃ v, h v < 0 := by
    by_contra hc
    push Not at hc
    exact hv₀ ((sum_eq_zero_iff_of_nonneg fun v _ => hc v).1 hsum v₀ hv₀Q)
  have hpos : ∃ v, (-h) v < 0 := by
    by_contra hc
    push Not at hc
    have h1 : ∑ v ∈ Q, (-h) v = 0 := by simp [hsum]
    have := (sum_eq_zero_iff_of_nonneg fun v _ => hc v).1 h1 v₀ hv₀Q
    exact hv₀ (by simpa using this)
  obtain ⟨s, hs, hs0, hsz⟩ := exists_endpoint hx hneg
  obtain ⟨t, ht, ht0, htz⟩ := exists_endpoint hx hpos
  have e : vshift x (-h) t = vshift x h (-t) := by funext v; simp [vshift]
  rw [e] at ht0 htz
  have g1 := IH _ hs0 hsz
  have g2 := IH _ ht0 htz
  obtain ⟨c1, c2⟩ := clique_chord w (fun v => (hx v).le) Q hQ hsupp hsum hZ hs ht hs0 ht0
  have k1 := mul_nonneg ht.le g1.1
  have k2 := mul_nonneg hs.le g2.1
  have hst : 0 < s + t := by linarith
  have h0 : 0 ≤ gw G w x := by
    by_contra hc
    have := mul_neg_of_pos_of_neg hst (not_le.1 hc)
    linarith
  refine ⟨h0, fun hz => ?_⟩
  rw [hz, mul_zero] at c1 c2
  have z1 : gw G w (vshift x h s) = 0 :=
    (mul_eq_zero.1 (by linarith : t * gw G w (vshift x h s) = 0)).resolve_left ht.ne'
  have z2 : gw G w (vshift x h (-t)) = 0 :=
    (mul_eq_zero.1 (by linarith : s * gw G w (vshift x h (-t)) = 0)).resolve_left hs.ne'
  obtain ⟨d1, d2⟩ := c2 (by rw [z1, z2]; ring)
  refine ⟨_, _, g1.2 z1, g2.2 z2, fun v hv => ?_, fun v hv => ?_, d1,
    fun v hv hw => d2 v hv (hx v) hw⟩
  · have := mul_nonneg hs.le hv
    unfold vshift; linarith [hx v]
  · have := mul_nonneg ht.le (neg_nonneg.2 hv)
    unfold vshift; linarith [hx v]

omit [Fintype V] in
theorem pair_clique {p q : V} (h : G.Adj p q) : IsCliqueF G {p, q} := by
  intro a ha b hb hab
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact h
  · exact h.symm
  · exact (hab rfl).elim

/-- Adjacent twins have equal weights in a case of equality. -/
theorem twin_rule (hx : ∀ v, 0 < x v)
    (IH : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∃ v, y v = 0) → Good G w y) {p q : V}
    (hpq : G.Adj p q) (hnb : nb G p = nb G q) (h0 : gw G w x = 0) : w p = w q := by
  have hne := G.ne_of_adj hpq
  have hZv : Zv G x p = Zv G x q := by unfold Zv; rw [hnb]
  have hp : vdir p q q 1 0 p = 1 := by simp [vdir, hne]
  have hq : vdir p q q 1 0 q = -1 := by simp [vdir, hne.symm]
  obtain ⟨-, hs⟩ := segment (h := vdir p q q 1 0) hx IH (pair_clique hpq)
    (fun v hv => by
      simp only [mem_insert, mem_singleton, not_or] at hv
      simp [vdir, hv.1, hv.2]) ⟨p, by rw [hp]; exact one_ne_zero⟩
    (by rw [sum_pair hne, hp, hq]; ring) (by rw [sum_pair hne, hp, hq, hZv]; ring)
  obtain ⟨_, _, -, -, -, -, h1, -⟩ := hs h0
  rw [sum_pair hne, hp, hq] at h1
  have hE : ∀ v, nb G v = nb G p → Ev G x v (fun I => ∑ u ∈ I, w u) =
      w v * Zv G x p + S G x (fun J => Disjoint J (nb G p)) (fun J => ∑ u ∈ J, w u) := by
    intro v hv
    rw [Ev, hv, Zv, ← S_const_mul, ← S_add]
    apply S_congr (fun _ _ => Iff.rfl)
    intro J _ hJ
    have : v ∉ J := fun h => disjoint_left.1 hJ h (hv ▸ self_mem_nb G v)
    rw [sum_insert this, mul_one]
  rw [hE p rfl, hE q hnb.symm] at h1
  have h2 : (w p - w q) * Zv G x p = 0 := by linarith
  have h3 : 0 < Zv G x p := one_pos.trans_le (one_le_Zv (fun v => (hx v).le) p)
  linarith [(mul_eq_zero.1 h2).resolve_right h3.ne']

/-- An extra neighbor makes the vacancy sum smaller. -/
theorem Zv_lt (hx : ∀ v, 0 < x v) {p q y : V} (hsub : nb G q ⊆ nb G p) (hy : y ∈ nb G p)
    (hyq : y ∉ nb G q) : Zv G x p < Zv G x q := by
  have hx0 : ∀ v, 0 ≤ x v := fun v => (hx v).le
  have h1 := S_split G x (fun J => Disjoint J (nb G q)) (fun _ => 1) (fun J => y ∈ J)
  have h2 : S G x (fun J => Disjoint J (nb G q) ∧ y ∈ J) (fun _ => 1) =
      x y * S G x (fun J => Disjoint J (nb G y) ∧ Disjoint (insert y J) (nb G q)) (fun _ => 1) :=
    S_insert G x (fun J => Disjoint J (nb G q)) (fun _ => 1) y
  have h3 : 1 ≤ S G x (fun J => Disjoint J (nb G y) ∧ Disjoint (insert y J) (nb G q))
      (fun _ => 1) := S_one_ge hx0 (by simp [hyq])
  have h4 : Zv G x p ≤ S G x (fun J => Disjoint J (nb G q) ∧ y ∉ J) (fun _ => 1) :=
    S_le_of_imp hx0 (fun J _ hJ => ⟨disjoint_of_subset_right hsub hJ,
      fun h => disjoint_left.1 hJ h hy⟩) (fun _ _ _ => zero_le_one)
  have h5 : 0 < x y * S G x (fun J => Disjoint J (nb G y) ∧ Disjoint (insert y J) (nb G q))
      (fun _ => 1) := mul_pos (hx y) (by linarith)
  have h6 : Zv G x q = S G x (fun J => Disjoint J (nb G q)) (fun _ => 1) := rfl
  rw [h6, h1, h2]
  linarith

theorem clique_rule (hx : ∀ v, 0 < x v)
    (IH : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∃ v, y v = 0) → Good G w y)
    (hQ : IsCliqueF G Q) (hsupp : ∀ v, v ∉ Q → h v = 0) (hne : ∃ v, h v ≠ 0)
    (hsum : ∑ v ∈ Q, h v = 0) (hZ : ∑ v ∈ Q, h v * Zv G x v = 0) : Good G w x := by
  obtain ⟨hF, hs⟩ := segment hx IH hQ hsupp hne hsum hZ
  refine ⟨hF, fun h0 => ?_⟩
  obtain ⟨y, z, ry, rz, py, pz, -, hu⟩ := hs h0
  -- edges and paths that are present at one endpoint
  have edge : ∀ a b, G.Adj a b → (0 ≤ h a ∧ 0 ≤ h b ∨ h a ≤ 0 ∧ h b ≤ 0) → w a = w b := by
    rintro a b hab (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ry.1 a b (py a h1) (py b h2) hab
    · exact rz.1 a b (pz a h1) (pz b h2) hab
  have path : ∀ a b c, G.Adj a b → G.Adj b c → a ≠ c → ¬ G.Adj a c →
      (0 ≤ h a ∧ 0 ≤ h b ∧ 0 ≤ h c ∨ h a ≤ 0 ∧ h b ≤ 0 ∧ h c ≤ 0) → w b = 0 := by
    rintro a b c hab hbc hac hn (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ry.2 a b c (py a h1) (py b h2) (py c h3) hab hbc hac hn
    · exact rz.2 a b c (pz a h1) (pz b h2) (pz c h3) hab hbc hac hn
  have out : ∀ v, v ∉ Q → ∀ q, G.Adj v q → w v = w q := by
    intro v hv q hvq
    rcases le_total 0 (h q) with h1 | h1
    · exact edge v q hvq (Or.inl ⟨(hsupp v hv).ge, h1⟩)
    · exact edge v q hvq (Or.inr ⟨(hsupp v hv).le, h1⟩)
  -- an outside vertex with nonzero weight sees all of `Q` or nothing
  have claim : ∀ v, v ∉ Q → w v ≠ 0 → (∃ q ∈ Q, G.Adj v q) → ∀ q ∈ Q, G.Adj v q := by
    intro v hv hwv ⟨q₀, hq₀, hadj₀⟩ q hq
    have hs0 : ∑ u ∈ Q.filter (fun u => G.Adj v u), h u = 0 := by
      rw [← hu v hv hwv, sN]
      apply sum_subset
      · intro u hu'
        exact mem_nb.2 (Or.inr (mem_filter.1 hu').2)
      · intro u hu1 hu2
        apply hsupp
        intro huQ
        rcases mem_nb.1 hu1 with rfl | h'
        · exact hv huQ
        · exact hu2 (mem_filter.2 ⟨huQ, h'⟩)
    have hne' : (Q.filter (fun u => G.Adj v u)).Nonempty := ⟨q₀, mem_filter.2 ⟨hq₀, hadj₀⟩⟩
    have hv0 := hsupp v hv
    by_contra hvq
    have fin : ∀ q₁, q₁ ∈ Q.filter (fun u => G.Adj v u) →
        (0 ≤ h q₁ ∧ 0 ≤ h q ∨ h q₁ ≤ 0 ∧ h q ≤ 0) → False := by
      intro q₁ hq₁ hsg
      obtain ⟨m1, m2⟩ := mem_filter.1 hq₁
      have hq1 : q₁ ≠ q := by rintro rfl; exact hvq m2
      have : w q₁ = 0 := path v q₁ q m2 (hQ q₁ m1 q hq hq1) (by rintro rfl; exact hv hq) hvq
        (hsg.imp (fun h => ⟨hv0.ge, h.1, h.2⟩) (fun h => ⟨hv0.le, h.1, h.2⟩))
      exact hwv (by rw [out v hv q₁ m2, this])
    rcases le_total 0 (h q) with h1 | h1
    · have : ∃ q₁ ∈ Q.filter (fun u => G.Adj v u), 0 ≤ h q₁ := by
        by_contra hc
        push Not at hc
        exact (sum_neg hc hne').ne hs0
      obtain ⟨q₁, m, m'⟩ := this
      exact fin q₁ m (Or.inl ⟨m', h1⟩)
    · have : ∃ q₁ ∈ Q.filter (fun u => G.Adj v u), h q₁ ≤ 0 := by
        by_contra hc
        push Not at hc
        exact (sum_pos hc hne').ne' hs0
      obtain ⟨q₁, m, m'⟩ := this
      exact fin q₁ m (Or.inr ⟨m', h1⟩)
  -- `w` is constant on `Q`
  have onQ : ∀ p ∈ Q, ∀ q ∈ Q, w p = w q := by
    by_cases h1 : ∃ v, v ∉ Q ∧ w v ≠ 0 ∧ ∃ q ∈ Q, G.Adj v q
    · obtain ⟨v, hv, hwv, hex⟩ := h1
      have h2 := claim v hv hwv hex
      intro p hp q hq
      rw [← out v hv p (h2 p hp), ← out v hv q (h2 q hq)]
    · have h2 : ∀ v, v ∉ Q → ∀ q ∈ Q, G.Adj v q → w q = 0 := by
        intro v hv q hq hvq
        by_contra hc
        exact h1 ⟨v, hv, by rw [out v hv q hvq]; exact hc, q, hq, hvq⟩
      -- vertices of `Q` without neighbors outside
      have nbQ : ∀ q ∈ Q, (∀ v, v ∉ Q → ¬ G.Adj v q) → nb G q = Q := by
        intro q hq hno
        apply subset_antisymm _ (clique_subset_nb hQ hq)
        intro v hv
        by_contra hvQ
        rcases mem_nb.1 hv with rfl | h'
        · exact hvQ hq
        · exact hno v hvQ h'.symm
      by_cases h3 : ∃ a ∈ Q, ∃ v, v ∉ Q ∧ G.Adj v a
      · obtain ⟨a, ha, v, hv, hva⟩ := h3
        have hwa := h2 v hv a ha hva
        have zero : ∀ q ∈ Q, w q = 0 := by
          intro q hq
          by_contra hwq
          have hqno : ∀ v, v ∉ Q → ¬ G.Adj v q := fun v hv h' => hwq (h2 v hv q hq h')
          have hnbq := nbQ q hq hqno
          -- attached vertices have the opposite sign
          have opp : ∀ b ∈ Q, (∃ v, v ∉ Q ∧ G.Adj v b) →
              ¬ (0 ≤ h b ∧ 0 ≤ h q ∨ h b ≤ 0 ∧ h q ≤ 0) := by
            rintro b hb ⟨v, hv, hvb⟩ hsg
            have hwb := h2 v hv b hb hvb
            have hbq : b ≠ q := by rintro rfl; exact hwq hwb
            exact hwq (by rw [← edge b q (hQ b hb q hq hbq) hsg, hwb])
          have hsz : ∑ b ∈ Q, h b * (Zv G x q - Zv G x b) = 0 := by
            simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, hZ]; ring
          have hZb : ∀ b ∈ Q, ¬ (∃ v, v ∉ Q ∧ G.Adj v b) → Zv G x b = Zv G x q := by
            intro b hb hno
            push Not at hno
            unfold Zv
            rw [nbQ b hb hno, hnbq]
          have hZa : ∀ b ∈ Q, (∃ v, v ∉ Q ∧ G.Adj v b) → 0 < Zv G x q - Zv G x b := by
            rintro b hb ⟨v, hv, hvb⟩
            have := Zv_lt (G := G) hx (p := b) (q := q) (y := v)
              (by rw [hnbq]; exact clique_subset_nb hQ hb) (mem_nb.2 (Or.inr hvb.symm))
              (by rw [hnbq]; exact hv)
            linarith
          rcases le_total 0 (h q) with hq0 | hq0
          · have hn : ∀ b ∈ Q, (∃ v, v ∉ Q ∧ G.Adj v b) → h b < 0 := fun b hb hex => by
              by_contra hc
              exact opp b hb hex (Or.inl ⟨not_lt.1 hc, hq0⟩)
            have : ∑ b ∈ Q, h b * (Zv G x q - Zv G x b) < 0 := by
              apply sum_neg' _ ⟨a, ha, mul_neg_of_neg_of_pos (hn a ha ⟨v, hv, hva⟩)
                (hZa a ha ⟨v, hv, hva⟩)⟩
              intro b hb
              by_cases hex : ∃ v, v ∉ Q ∧ G.Adj v b
              · exact (mul_neg_of_neg_of_pos (hn b hb hex) (hZa b hb hex)).le
              · rw [hZb b hb hex, sub_self, mul_zero]
            exact this.ne hsz
          · have hn : ∀ b ∈ Q, (∃ v, v ∉ Q ∧ G.Adj v b) → 0 < h b := fun b hb hex => by
              by_contra hc
              exact opp b hb hex (Or.inr ⟨not_lt.1 hc, hq0⟩)
            have : 0 < ∑ b ∈ Q, h b * (Zv G x q - Zv G x b) := by
              apply sum_pos' _ ⟨a, ha, mul_pos (hn a ha ⟨v, hv, hva⟩) (hZa a ha ⟨v, hv, hva⟩)⟩
              intro b hb
              by_cases hex : ∃ v, v ∉ Q ∧ G.Adj v b
              · exact (mul_pos (hn b hb hex) (hZa b hb hex)).le
              · rw [hZb b hb hex, sub_self, mul_zero]
            exact this.ne' hsz
        intro p hp q hq
        rw [zero p hp, zero q hq]
      · push Not at h3
        intro p hp q hq
        by_cases hpq : p = q
        · rw [hpq]
        · exact twin_rule hx IH (hQ p hp q hq hpq)
            (by rw [nbQ p hp (h3 p hp), nbQ q hq (h3 q hq)]) h0
  have all : ∀ a b, G.Adj a b → w a = w b := by
    intro a b hab
    by_cases ha : a ∈ Q
    · by_cases hb : b ∈ Q
      · exact onQ a ha b hb
      · exact (out b hb a hab.symm).symm
    · exact out a ha b hab
  refine ⟨fun a b _ _ hab => all a b hab, fun a b c _ _ _ hab hbc hac hn => ?_⟩
  by_contra hwb
  by_cases ha : a ∈ Q
  · have hc : c ∉ Q := fun hc => hn (hQ a ha c hc hac)
    by_cases hb : b ∈ Q
    · exact hn (claim c hc (by rw [← all b c hbc]; exact hwb) ⟨b, hb, hbc.symm⟩ a ha).symm
    · rcases le_total 0 (h a) with h1 | h1
      · exact hwb (path a b c hab hbc hac hn (Or.inl ⟨h1, (hsupp b hb).ge, (hsupp c hc).ge⟩))
      · exact hwb (path a b c hab hbc hac hn (Or.inr ⟨h1, (hsupp b hb).le, (hsupp c hc).le⟩))
  · by_cases hc : c ∈ Q
    · by_cases hb : b ∈ Q
      · exact hn (claim a ha (by rw [all a b hab]; exact hwb) ⟨b, hb, hab⟩ c hc)
      · rcases le_total 0 (h c) with h1 | h1
        · exact hwb (path a b c hab hbc hac hn (Or.inl ⟨(hsupp a ha).ge, (hsupp b hb).ge, h1⟩))
        · exact hwb (path a b c hab hbc hac hn (Or.inr ⟨(hsupp a ha).le, (hsupp b hb).le, h1⟩))
    · rcases le_total 0 (h b) with h1 | h1
      · exact hwb (path a b c hab hbc hac hn (Or.inl ⟨(hsupp a ha).ge, h1, (hsupp c hc).ge⟩))
      · exact hwb (path a b c hab hbc hac hn (Or.inr ⟨(hsupp a ha).le, h1, (hsupp c hc).le⟩))

/-- Adjacent vertices with the same vacancy probability. -/
theorem equal_rule (hx : ∀ v, 0 < x v)
    (IH : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∃ v, y v = 0) → Good G w y) {p q : V}
    (hpq : G.Adj p q) (hZv : Zv G x p = Zv G x q) : Good G w x := by
  have hne := G.ne_of_adj hpq
  have hp : vdir p q q 1 0 p = 1 := by simp [vdir, hne]
  have hq : vdir p q q 1 0 q = -1 := by simp [vdir, hne.symm]
  exact clique_rule (h := vdir p q q 1 0) hx IH (pair_clique hpq)
    (fun v hv => by
      simp only [mem_insert, mem_singleton, not_or] at hv
      simp [vdir, hv.1, hv.2]) ⟨p, by rw [hp]; exact one_ne_zero⟩
    (by rw [sum_pair hne, hp, hq]; ring) (by rw [sum_pair hne, hp, hq, hZv]; ring)

theorem triangle_rule (hx : ∀ v, 0 < x v)
    (IH : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∃ v, y v = 0) → Good G w y) {p q r : V}
    (hpq : G.Adj p q) (hqr : G.Adj q r) (hpr : G.Adj p r) : Good G w x := by
  have n1 := G.ne_of_adj hpq
  have n2 := G.ne_of_adj hqr
  have n3 := G.ne_of_adj hpr
  have hQ : IsCliqueF G {p, q, r} := by
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | assumption | exact G.adj_symm ‹_›
  have sum3 : ∀ f : V → ℝ, ∑ v ∈ ({p, q, r} : Finset V), f v = f p + (f q + f r) := fun f => by
    rw [sum_insert (by simp [n1, n3]), sum_pair n2]
  -- a direction with prescribed values on the triangle
  have go : ∀ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) → α + (β + γ) = 0 →
      α * Zv G x p + (β * Zv G x q + γ * Zv G x r) = 0 → Good G w x := by
    intro α β γ hnz h1 h2
    let h : V → ℝ := fun v => if v = p then α else if v = q then β else if v = r then γ else 0
    have ep : h p = α := by simp [h]
    have eq' : h q = β := by simp [h, n1.symm]
    have er : h r = γ := by simp [h, n3.symm, n2.symm]
    refine clique_rule (h := h) hx IH hQ (fun v hv => ?_) ?_ ?_ ?_
    · simp only [mem_insert, mem_singleton, not_or] at hv
      simp [h, hv.1, hv.2.1, hv.2.2]
    · rcases hnz with h' | h' | h'
      · exact ⟨p, by rw [ep]; exact h'⟩
      · exact ⟨q, by rw [eq']; exact h'⟩
      · exact ⟨r, by rw [er]; exact h'⟩
    · rw [sum3, ep, eq', er]; exact h1
    · rw [sum3, ep, eq', er]; exact h2
  by_cases h1 : Zv G x q = Zv G x r
  · exact go 0 1 (-1) (Or.inr (Or.inl one_ne_zero)) (by ring) (by rw [h1]; ring)
  · exact go (Zv G x q - Zv G x r) (Zv G x r - Zv G x p) (Zv G x p - Zv G x q)
      (Or.inl (sub_ne_zero.2 h1)) (by ring) (by ring)

end
end DaviesKangOccupancy
