import Statistics.EvenCycle
import Statistics.Components

/-!
# Paths and cycles

* `even_good`: graphs that embed as induced subgraphs into an even cycle.
* `odd_good`: odd cycles with at least five vertices, from the statement with fewer positive
  activities and the statement for the cycle with one short chord.
-/

open Finset
open scoped Classical
noncomputable section
namespace DaviesKangOccupancy
universe u

/-- the cycle on `Fin (M + 4)`. -/
def cyc (M : ℕ) : SimpleGraph (Fin (M + 3 + 1)) where
  Adj u v := v = u + 1 ∨ u = v + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => Cyc.ne_succ u (h.elim id id)⟩

theorem cyc_adj {M : ℕ} (u v : Fin (M + 3 + 1)) : (cyc M).Adj u v ↔ v = u + 1 ∨ u = v + 1 :=
  Iff.rfl

/-! ### even cycles and their induced subgraphs -/

theorem even_good {V : Type u} [Fintype V] {G : SimpleGraph V} {M : ℕ} (heven : Even (M + 3 + 1))
    (g : V ↪ Fin (M + 3 + 1)) (hg : ∀ u v, G.Adj u v ↔ (cyc M).Adj (g u) (g v))
    {w x : V → ℝ} (hx : ∀ v, 0 < x v)
    (IH : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → (∃ v, y v = 0) → Good G w y) : Good G w x := by
  have hGc : G = (cyc M).comap g := by ext u v; exact hg u v
  set X : Fin (M + 3 + 1) → ℝ := Function.extend g x (0 : Fin (M + 3 + 1) → ℝ) with hX
  set W : Fin (M + 3 + 1) → ℝ := Function.extend g w (0 : Fin (M + 3 + 1) → ℝ) with hW
  have eX : ∀ v, X (g v) = x v := fun v => g.injective.extend_apply x _ v
  have eW : ∀ v, W (g v) = w v := fun v => g.injective.extend_apply w _ v
  have hoff : ∀ i, i ∉ Set.range g → X i = 0 := fun i hi =>
    Function.extend_apply' x (0 : Fin (M + 3 + 1) → ℝ) i (fun ⟨v, hv⟩ => hi ⟨v, hv⟩)
  have hX0 : ∀ i, 0 ≤ X i := by
    intro i
    by_cases hi : i ∈ Set.range g
    · obtain ⟨v, rfl⟩ := hi; rw [eX]; exact (hx v).le
    · rw [hoff i hi]
  have hgw : gw (cyc M) W X = gw G w x := by
    rw [gw_transport (cyc M) g W X hoff, ← hGc]
    congr 1 <;> funext v
    · exact eW v
    · exact eX v
  obtain ⟨h1, h2⟩ := Cyc.cycle_main (G := cyc M) cyc_adj heven hX0 W
  rw [hgw] at h1 h2
  refine ⟨h1, fun h0 => ?_⟩
  -- two different neighbors make the weights vanish
  have key : ∀ a b c, G.Adj a b → G.Adj b c → a ≠ c → w a = 0 ∧ w b = 0 ∧ w c = 0 := by
    intro a b c hab hbc hac
    have hab' := (hg a b).1 hab
    have hbc' := (hg b c).1 hbc
    have hac' : g a ≠ g c := g.injective.ne hac
    have fin : ∀ p q, g p + 1 = g b → g b + 1 = g q → w p = 0 ∧ w b = 0 ∧ w q = 0 := by
      intro p q hp hq
      have e : g b - 1 = g p := by rw [← hp, add_sub_cancel_right]
      have := h2 h0 (g b) (by rw [e, eX]; exact hx p) (by rw [eX]; exact hx b)
        (by rw [hq, eX]; exact hx q)
      rw [e, hq, eW, eW, eW] at this
      exact this
    rcases hab' with h | h <;> rcases hbc' with h' | h'
    · exact fin a c h.symm h'.symm
    · exact (hac' (add_right_cancel (h.symm.trans h'))).elim
    · exact (hac' (h.trans h'.symm)).elim
    · obtain ⟨r1, r2, r3⟩ := fin c a h'.symm h.symm
      exact ⟨r3, r2, r1⟩
  constructor
  · intro a b _ _ hab
    by_cases h3 : ∃ c, G.Adj b c ∧ a ≠ c
    · obtain ⟨c, hc, hac⟩ := h3
      obtain ⟨r1, r2, -⟩ := key a b c hab hc hac
      rw [r1, r2]
    by_cases h4 : ∃ c, G.Adj a c ∧ b ≠ c
    · obtain ⟨c, hc, hbc⟩ := h4
      obtain ⟨r1, r2, -⟩ := key b a c hab.symm hc hbc
      rw [r1, r2]
    push Not at h3 h4
    refine twin_rule hx IH hab ?_ h0
    ext c
    rw [mem_nb, mem_nb]
    constructor
    · rintro (rfl | h)
      · exact Or.inr hab.symm
      · exact Or.inl (h4 c h).symm
    · rintro (rfl | h)
      · exact Or.inr hab
      · exact Or.inl (h3 c h).symm
  · intro a b c _ _ _ hab hbc hac _
    exact (key a b c hab hbc hac).2.1

/-! ### odd cycles -/

theorem const_of_succ {N : ℕ} (w : Fin (N + 1) → ℝ) (h : ∀ i, w i = w (i + 1)) :
    ∀ i, w i = w 0 := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← ih, h i.castSucc, Fin.coeSucc_eq_succ]

/-- Around an odd cycle, increases and decreases cannot alternate. -/
theorem exists_monotone {N : ℕ} (hodd : Odd (N + 1)) (a : Fin (N + 1) → ℝ)
    (hne : ∀ i, a i ≠ a (i + 1)) :
    ∃ i, (a i < a (i + 1) ∧ a (i + 1) < a (i + 1 + 1)) ∨
      (a (i + 1 + 1) < a (i + 1) ∧ a (i + 1) < a i) := by
  by_contra hc
  push Not at hc
  let s : Fin (N + 1) → ℝ := fun i => if a i < a (i + 1) then 1 else -1
  have hs : ∀ i, s (i + 1) = -1 * s i := by
    intro i
    obtain ⟨h1, h2⟩ := hc i
    simp only [s]
    by_cases h : a i < a (i + 1)
    · have : ¬ a (i + 1) < a (i + 1 + 1) := not_lt.2 (h1 h)
      simp [h, this]
    · have h3 : a (i + 1) < a i := lt_of_le_of_ne (not_lt.1 h) (hne i).symm
      have h4 : a (i + 1) < a (i + 1 + 1) := by
        by_contra h5
        have h6 := lt_of_le_of_ne (not_lt.1 h5) (hne (i + 1)).symm
        exact absurd h3 (not_lt.2 (h2 h6))
      simp [h, h4]
  have h1 : ∏ i, s (i + 1) = ∏ i, s i :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (N + 1))) s
  simp_rw [hs] at h1
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hodd.neg_one_pow] at h1
  have h2 : ∏ i, s i ≠ 0 := prod_ne_zero_iff.2 fun i _ => by
    simp only [s]; split_ifs <;> norm_num
  apply h2; linarith

theorem gw_zero {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    gw G (fun _ => 0) x = 0 := by
  have h : S G x (fun _ => True) (fun _ => 0) = 0 := by simp [S]
  rw [gw, varf_score, vbw]
  simp [h]

theorem three_ne {M : ℕ} : (1 : Fin (M + 3 + 1)) + 1 + 1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_add] at this
  simp only [Fin.val_one, Fin.val_zero] at this
  rw [Nat.mod_eq_of_lt (show 1 + 1 < M + 3 + 1 by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- On the cycle, with or without the chord from `i` to `i + 2`, the rule forces `w = 0`. -/
theorem rule_zero {M : ℕ} {H : SimpleGraph (Fin (M + 3 + 1))} (hH : ∀ i, H.Adj i (i + 1))
    (i : Fin (M + 3 + 1)) (hn : ¬ H.Adj (i + 1) (i + 1 + 1 + 1)) {w x : Fin (M + 3 + 1) → ℝ}
    (hx : ∀ v, 0 < x v) (h : Rule H w x) : ∀ v, w v = 0 := by
  have h1 := const_of_succ w fun i => h.1 i (i + 1) (hx _) (hx _) (hH i)
  have h2 := h.2 (i + 1) (i + 1 + 1) (i + 1 + 1 + 1) (hx _) (hx _) (hx _) (hH _) (hH _)
    (fun h => Cyc.two_ne (M := M) (by
      have h' : i + 1 + (1 + 1) = i + 1 := by rw [← add_assoc]; exact h.symm
      exact add_eq_left.1 h')) hn
  intro v
  rw [h1 v, ← h1 (i + 1 + 1), h2]

theorem cyc_no_chord {M : ℕ} (i : Fin (M + 3 + 1)) : ¬ (cyc M).Adj i (i + 1 + 1) := by
  rintro (h | h)
  · exact Cyc.ne_succ _ (add_right_cancel h).symm
  · have h' : i + (1 + 1 + 1) = i := by rw [← add_assoc, ← add_assoc]; exact h.symm
    exact three_ne (add_eq_left.1 h')

theorem ne_add_two {M : ℕ} (i : Fin (M + 3 + 1)) : i ≠ i + 1 + 1 := fun h =>
  Cyc.two_ne (M := M) (by
    have h' : i + (1 + 1) = i := by rw [← add_assoc]; exact h.symm
    exact add_eq_left.1 h')

theorem odd_good {M : ℕ} (hodd : Odd (M + 3 + 1)) {w x : Fin (M + 3 + 1) → ℝ} (hx : ∀ v, 0 < x v)
    (IH : ∀ y : Fin (M + 3 + 1) → ℝ, (∀ v, 0 ≤ y v) → (∃ v, y v = 0) → Good (cyc M) w y)
    (Hplus : ∀ i (y : Fin (M + 3 + 1) → ℝ), (∀ v, 0 < y v) →
      Good (addEdge (cyc M) i (i + 1 + 1)) w y) : Good (cyc M) w x := by
  by_cases hw : ∀ v, w v = 0
  · have : w = fun _ => 0 := funext hw
    rw [this]
    exact ⟨(gw_zero _ _).ge, fun _ => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩⟩
  have hsucc : ∀ i, (cyc M).Adj i (i + 1) := fun i => Or.inl rfl
  -- a minimizer with positive activities is impossible
  have nomin : ∀ y : Fin (M + 3 + 1) → ℝ, (∀ v, 0 < y v) → gw (cyc M) w y ≤ 0 →
      (∀ z : Fin (M + 3 + 1) → ℝ, (∀ v, 0 < z v) → ∑ v, z v = ∑ v, y v →
        gw (cyc M) w y ≤ gw (cyc M) w z) → False := by
    intro y hy hy0 hmin
    have hZ := Z_pos (G := cyc M) (fun v => (hy v).le)
    by_cases heq : ∃ i, vac (cyc M) y i = vac (cyc M) y (i + 1)
    · obtain ⟨i, hi⟩ := heq
      have hZv : Zv (cyc M) y i = Zv (cyc M) y (i + 1) := by
        have h1 : Zv (cyc M) y i / Z (cyc M) y = Zv (cyc M) y (i + 1) / Z (cyc M) y := hi
        rwa [div_left_inj₀ hZ.ne'] at h1
      have hgood := equal_rule (w := w) hy IH (hsucc i) hZv
      exact hw (rule_zero hsucc 0 (cyc_no_chord _) hy (hgood.2 (le_antisymm hy0 hgood.1)))
    · push Not at heq
      obtain ⟨i, hi⟩ := exists_monotone hodd (vac (cyc M) y) heq
      have hG := Hplus i y hy
      have hpos : 0 < gw (addEdge (cyc M) i (i + 1 + 1)) w y := by
        refine lt_of_le_of_ne hG.1 fun h0 => hw ?_
        refine rule_zero (fun i => Or.inl (hsucc i)) i ?_ hy (hG.2 h0.symm)
        rintro (h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩)
        · exact cyc_no_chord _ h
        · exact Cyc.ne_succ i h.symm
        · exact Cyc.ne_succ _ h
      set p := vac (cyc M) y i
      set q := vac (cyc M) y (i + 1)
      set r := vac (cyc M) y (i + 1 + 1)
      have hd : r - p ≠ 0 := by
        rcases hi with h | h
        · exact (by linarith [h.1, h.2] : 0 < r - p).ne'
        · exact (by linarith [h.1, h.2] : r - p < 0).ne
      have ha : 0 < (r - q) / (r - p) := by
        rcases hi with h | h
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      have hb : 0 < (q - p) / (r - p) := by
        rcases hi with h | h
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      exact edge_step hy hmin (hsucc i) (hsucc (i + 1)) (cyc_no_chord i) (ne_add_two i)
        (lt_of_le_of_lt hy0 hpos) ha hb (by field_simp; ring) (by
          change (r - q) / (r - p) * p - q + (q - p) / (r - p) * r = 0
          field_simp; ring)
  have hxpos : 0 < gw (cyc M) w x := by
    by_contra hc
    have hc := not_lt.1 hc
    set T := ∑ v, x v with hT
    have hxK : x ∈ Stat.Kset T T := ⟨fun v => (hx v).le, le_rfl, le_rfl⟩
    have hT0 : 0 ≤ T := sum_nonneg fun v _ => (hx v).le
    have hcont : ContinuousOn (gw (cyc M) w) (Stat.Kset T T) :=
      (continuous_gw (cyc M) w T).mono fun y hy => ⟨hy.1, hT0.trans hy.2.1, hy.2.2⟩
    obtain ⟨y, hyK, hymin⟩ := (Stat.isCompact_Kset T T).exists_isMinOn ⟨x, hxK⟩ hcont
    have hymin' : ∀ z, z ∈ Stat.Kset T T → gw (cyc M) w y ≤ gw (cyc M) w z := fun z hz =>
      isMinOn_iff.1 hymin z hz
    have hyT : ∑ v, y v = T := le_antisymm hyK.2.2 hyK.2.1
    have hyx := hymin' x hxK
    have inK : ∀ z : Fin (M + 3 + 1) → ℝ, (∀ v, 0 < z v) → ∑ v, z v = T → z ∈ Stat.Kset T T :=
      fun z h1 h2 => ⟨fun v => (h1 v).le, h2.ge, h2.le⟩
    by_cases hz : ∃ v, y v = 0
    · have h0 := (IH y hyK.1 hz).1
      exact nomin x hx hc fun z h1 h2 => by
        have := hymin' z (inK z h1 h2); linarith
    · push Not at hz
      exact nomin y (fun v => lt_of_le_of_ne (hyK.1 v) (Ne.symm (hz v))) (hyx.trans hc)
        fun z h1 h2 => hymin' z (inK z h1 (h2.trans hyT))
  exact ⟨hxpos.le, fun h0 => (hxpos.ne' h0).elim⟩

/-- The cycle with a short chord has no claw. -/
theorem clawFree_chord {M : ℕ} (i : Fin (M + 3 + 1)) :
    HardCore.ClawFree (addEdge (cyc M) i (i + 1 + 1)) := by
  intro c a b d ha hb hd hab had hbd
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have hik := ne_add_two i
  -- the three kinds of neighbors
  have kind : ∀ {u}, (addEdge (cyc M) i (i + 1 + 1)).Adj c u →
      u = c + 1 ∨ c = u + 1 ∨ (c = i ∧ u = i + 1 + 1) ∨ (c = i + 1 + 1 ∧ u = i) := by
    rintro u ((h | h) | ⟨-, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have adj1 : ∀ {u v}, v = u + 1 → (addEdge (cyc M) i (i + 1 + 1)).Adj u v := fun h =>
    Or.inl (Or.inl h)
  have two : ∀ {u v}, (addEdge (cyc M) i (i + 1 + 1)).Adj c u →
      (addEdge (cyc M) i (i + 1 + 1)).Adj c v → u ≠ v →
      ¬ (addEdge (cyc M) i (i + 1 + 1)).Adj u v →
      ¬ (c = i ∧ u = i + 1 + 1) ∧ ¬ (c = i + 1 + 1 ∧ u = i) ∨
        (c = i ∧ u = i + 1 + 1 ∧ c = v + 1) ∨ (c = i + 1 + 1 ∧ u = i ∧ v = c + 1) := by
    intro u v hu hv huv hnuv
    by_cases h1 : c = i ∧ u = i + 1 + 1
    · right; left
      obtain ⟨rfl, rfl⟩ := h1
      rcases kind hv with h | h | h | h
      · exact (hnuv (adj1 (by rw [h])).symm).elim
      · exact ⟨rfl, rfl, h⟩
      · exact (huv h.2.symm).elim
      · exact (hik h.1).elim
    by_cases h2 : c = i + 1 + 1 ∧ u = i
    · right; right
      obtain ⟨rfl, rfl⟩ := h2
      rcases kind hv with h | h | h | h
      · exact ⟨rfl, rfl, h⟩
      · exact (hnuv (adj1 (add_right_cancel h).symm)).elim
      · exact (hik h.1.symm).elim
      · exact (huv h.2.symm).elim
    exact Or.inl ⟨h1, h2⟩
  have sm := fun h => n1 (SimpleGraph.Adj.symm h)
  have sm2 := fun h => n2 (SimpleGraph.Adj.symm h)
  have sm3 := fun h => n3 (SimpleGraph.Adj.symm h)
  -- if `u` is the far end of the chord, then the other two coincide
  have far : ∀ {u v t}, (addEdge (cyc M) i (i + 1 + 1)).Adj c u →
      (addEdge (cyc M) i (i + 1 + 1)).Adj c v → (addEdge (cyc M) i (i + 1 + 1)).Adj c t →
      u ≠ v → u ≠ t → v ≠ t → ¬ (addEdge (cyc M) i (i + 1 + 1)).Adj u v →
      ¬ (addEdge (cyc M) i (i + 1 + 1)).Adj u t →
      ¬ (c = i ∧ u = i + 1 + 1) ∧ ¬ (c = i + 1 + 1 ∧ u = i) := by
    intro u v t hu hv ht huv hut hvt h1 h2
    rcases two hu hv huv h1 with h | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact h
    · rcases two hu ht hut h2 with h | ⟨-, -, e4⟩ | ⟨e4, -, -⟩
      · exact h
      · exact (hvt (add_right_cancel (e3.symm.trans e4))).elim
      · exact (hik (e1.symm.trans e4)).elim
    · rcases two hu ht hut h2 with h | ⟨e4, -, -⟩ | ⟨-, -, e4⟩
      · exact h
      · exact (hik (e4.symm.trans e1)).elim
      · exact (hvt (e3.trans e4.symm)).elim
  have fa := far ha hb hd hab had hbd n1 n2
  have fb := far hb ha hd hab.symm hbd had sm n3
  have fd := far hd ha hb had.symm hbd.symm hab sm2 sm3
  have near : ∀ {u}, (addEdge (cyc M) i (i + 1 + 1)).Adj c u →
      ¬ (c = i ∧ u = i + 1 + 1) ∧ ¬ (c = i + 1 + 1 ∧ u = i) → u = c + 1 ∨ c = u + 1 := by
    intro u hu h
    rcases kind hu with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact (h.1 h').elim
    · exact (h.2 h').elim
  rcases near ha fa with h1 | h1 <;> rcases near hb fb with h2 | h2 <;>
    rcases near hd fd with h3 | h3
  · exact hab (h1.trans h2.symm)
  · exact hab (h1.trans h2.symm)
  · exact had (h1.trans h3.symm)
  · exact hbd (add_right_cancel (h2.symm.trans h3))
  · exact hbd (h2.trans h3.symm)
  · exact had (add_right_cancel (h1.symm.trans h3))
  · exact hab (add_right_cancel (h1.symm.trans h2))
  · exact hab (add_right_cancel (h1.symm.trans h2))

end DaviesKangOccupancy
