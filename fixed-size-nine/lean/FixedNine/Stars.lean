import FixedSize.Circuits

/-!
# Correlated thinning along disjoint stars

`weighted_circuits` allows a label with `d` conflicts to have weight `2^(-d)`. Here the centers of
disjoint two-edge stars get weight `1/2`. The price is a factor two for circuits that contain both
ends of a star. Averaging over a colouring gives all labels with two conflicts more than `1/4`.
-/

open Finset
open scoped Classical

noncomputable section

namespace FixedSize

variable {L X : Type*} {V : L → Finset X} {conf : L → L → Prop}

theorem mem_freeCircuits_sdiff {S N C : Finset L} :
    C ∈ freeCircuits V conf (S \ N) ↔ C ∈ freeCircuits V conf S ∧ Disjoint C N := by
  simp only [mem_freeCircuits, subset_sdiff]
  tauto

theorem sum_freeCircuits_sdiff (S N : Finset L) (f : Finset L → ℝ) :
    ∑ C ∈ freeCircuits V conf (S \ N), f C =
      ∑ C ∈ freeCircuits V conf S, if Disjoint C N then f C else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext C
  rw [mem_filter, mem_freeCircuits_sdiff]

/-- Weight of a circuit with correlated stars. -/
def starWeight (conf : L → L → Prop) (S K : Finset L) (w : L → ℝ) (C : Finset L) : ℝ :=
  (∏ z ∈ C, w z) * 2 ^ (K.filter (fun c => S.filter (conf c) ⊆ C)).card

theorem prod_double (C N : Finset L) (w : L → ℝ) :
    ∏ z ∈ C, (if z ∈ N then 2 * w z else w z) = 2 ^ (C ∩ N).card * ∏ z ∈ C, w z := by
  have : ∀ z ∈ C, (if z ∈ N then 2 * w z else w z) = (if z ∈ N then 2 else 1) * w z :=
    fun z _ => by split_ifs <;> ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_ite_mem, prod_const]

theorem star_circuits (hs : ∀ y z, conf y z → conf z y) (hr : ∀ z, ¬ conf z z)
    (S K : Finset L) (w : L → ℝ) (hK : K ⊆ S) (h0 : ∀ z ∈ S, 0 ≤ w z)
    (h1 : ∀ z ∈ S, z ∉ K → w z * 2 ^ (S.filter (conf z)).card ≤ 1)
    (hc : ∀ c ∈ K, w c = 1 / 2 ∧ (S.filter (conf c)).card = 2 ∧ ∀ y ∈ S, conf c y → y ∉ K)
    (hd : ∀ c ∈ K, ∀ c' ∈ K, c ≠ c' → ∀ y ∈ S, conf c y → ¬ conf c' y) :
    ∑ z ∈ S, w z - (cover V S).card ≤
      ∑ C ∈ freeCircuits V conf S, starWeight conf S K w C := by
  induction hn : K.card generalizing S K w with
  | zero =>
    rw [card_eq_zero] at hn
    subst hn
    simpa [starWeight] using weighted_circuits (V := V) hs hr S w h0
      (fun z hz => h1 z hz (notMem_empty z))
  | succ n ih =>
    obtain ⟨c, hcK⟩ := card_pos.1 (by omega : 0 < K.card)
    set K' := K.erase c with hK'
    have hn' : K'.card = n := by rw [hK', card_erase_of_mem hcK]; omega
    have hcS := hK hcK
    obtain ⟨wc, dc, nc⟩ := hc c hcK
    set N := S.filter (conf c) with hN
    have cN : c ∉ N := fun h => hr c (mem_filter.1 h).2
    have NK (y : L) (hy : y ∈ N) : y ∉ K := nc y (mem_filter.1 hy).1 (mem_filter.1 hy).2
    have cov (T : Finset L) (h : T ⊆ S) : ((cover V T).card : ℝ) ≤ (cover V S).card :=
      Nat.cast_le.2 (card_le_card (cover_mono h))
    have sub (T : Finset L) (h : T ⊆ S) (z : L) :
        (T.filter (conf z)).card ≤ (S.filter (conf z)).card :=
      card_le_card (filter_subset_filter _ h)
    -- keep the center
    have KA : K' ⊆ S \ N := fun y hy => by
      have hy' := mem_of_mem_erase hy
      exact mem_sdiff.2 ⟨hK hy', fun h => NK y h hy'⟩
    have FA : ∀ c' ∈ K', (S \ N).filter (conf c') = S.filter (conf c') := by
      intro c' hc'
      ext y
      simp only [mem_filter, mem_sdiff]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hy => ?_⟩, h.2⟩⟩
      exact hd c hcK c' (mem_of_mem_erase hc') (ne_of_mem_erase hc').symm y h.1
        (mem_filter.1 hy).2 h.2
    have A := ih (S \ N) K' (Function.update w c 1) KA
      (fun z hz => by
        by_cases e : z = c
        · subst e; rw [Function.update_self]; exact zero_le_one
        · rw [Function.update_of_ne e]; exact h0 z (mem_sdiff.1 hz).1)
      (fun z hz hzK => by
        by_cases e : z = c
        · subst e
          rw [Function.update_self, card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy h =>
            (mem_sdiff.1 hy).2 (mem_filter.2 ⟨(mem_sdiff.1 hy).1, h⟩))]
          simp
        · rw [Function.update_of_ne e]
          have hzS := (mem_sdiff.1 hz).1
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (h0 z hzS))
            (h1 z hzS fun h => hzK (mem_erase.2 ⟨e, h⟩))
          exact pow_le_pow_right₀ one_le_two (sub _ sdiff_subset z))
      (fun c' hc' => by
        have hc'' := mem_of_mem_erase hc'
        rw [Function.update_of_ne (ne_of_mem_erase hc'), FA c' hc']
        exact ⟨(hc c' hc'').1, (hc c' hc'').2.1, fun y hy h h' =>
          (hc c' hc'').2.2 y (mem_sdiff.1 hy).1 h (mem_of_mem_erase h')⟩)
      (fun a ha b hb hab y hy => hd a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab y
        (mem_sdiff.1 hy).1) hn'
    -- delete the center
    have KB : K' ⊆ S \ {c} := fun y hy =>
      mem_sdiff.2 ⟨hK (mem_of_mem_erase hy), by simpa using ne_of_mem_erase hy⟩
    have FB : ∀ c' ∈ K', (S \ {c}).filter (conf c') = S.filter (conf c') := by
      intro c' hc'
      ext y
      simp only [mem_filter, mem_sdiff, mem_singleton]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hy => ?_⟩, h.2⟩⟩
      subst hy
      exact (hc c' (mem_of_mem_erase hc')).2.2 y hcS h.2 hcK
    set wB : L → ℝ := fun z => if z ∈ N then 2 * w z else w z with hwB
    have B := ih (S \ {c}) K' wB KB
      (fun z hz => by
        have := h0 z (mem_sdiff.1 hz).1
        simp only [hwB]; split_ifs <;> linarith)
      (fun z hz hzK => by
        obtain ⟨hzS, hzc⟩ := mem_sdiff.1 hz
        rw [mem_singleton] at hzc
        have hb := h1 z hzS fun h => hzK (mem_erase.2 ⟨hzc, h⟩)
        have hz0 := h0 z hzS
        simp only [hwB]
        split_ifs with hzN
        · have hlt : ((S \ {c}).filter (conf z)).card + 1 ≤ (S.filter (conf z)).card := by
            apply card_lt_card
            refine ⟨filter_subset_filter _ sdiff_subset, fun h => ?_⟩
            have := h (mem_filter.2 ⟨hcS, hs _ _ (mem_filter.1 hzN).2⟩)
            simp at this
          have := pow_le_pow_right₀ (one_le_two (α := ℝ)) hlt
          rw [pow_succ] at this
          nlinarith
        · refine le_trans (mul_le_mul_of_nonneg_left ?_ hz0) hb
          exact pow_le_pow_right₀ one_le_two (sub _ sdiff_subset z))
      (fun c' hc' => by
        have hc'' := mem_of_mem_erase hc'
        rw [FB c' hc']
        refine ⟨?_, (hc c' hc'').2.1, fun y hy h h' =>
          (hc c' hc'').2.2 y (mem_sdiff.1 hy).1 h (mem_of_mem_erase h')⟩
        simp only [hwB]
        rw [ite_eq_right fun h => NK c' h hc'']
        exact (hc c' hc'').1)
      (fun a ha b hb hab y hy => hd a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab y
        (mem_sdiff.1 hy).1) hn'
    rw [sum_freeCircuits_sdiff] at A B
    have cA := cov (S \ N) sdiff_subset
    have cB := cov (S \ {c}) sdiff_subset
    have hNS : N ⊆ S := filter_subset _ _
    have sA : ∑ z ∈ S \ N, Function.update w c 1 z = ∑ z ∈ S, w z - ∑ z ∈ N, w z + 1 / 2 := by
      have hm : c ∈ S \ N := mem_sdiff.2 ⟨hcS, cN⟩
      rw [sum_update_of_mem' hm, sum_sdiff_eq_sub hNS, wc]; ring
    have sB : ∑ z ∈ S \ {c}, wB z = ∑ z ∈ S, w z + ∑ z ∈ N, w z - 1 / 2 := by
      have e1 : ∑ z ∈ S, wB z = ∑ z ∈ S, w z + ∑ z ∈ N, w z := by
        have : ∀ z ∈ S, wB z = w z + if z ∈ N then w z else 0 := fun z _ => by
          simp only [hwB]; split_ifs <;> ring
        rw [sum_congr rfl this, sum_add_distrib, ← sum_filter]
        congr 2
        ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hNS h, h⟩⟩
      rw [sum_sdiff_eq_sub (singleton_subset_iff.2 hcS), sum_singleton, e1]
      simp only [hwB]; rw [ite_eq_right cN, wc]
    have key : ∀ C ∈ freeCircuits V conf S,
        (if Disjoint C N then starWeight conf (S \ N) K' (Function.update w c 1) C else 0) +
        (if Disjoint C {c} then starWeight conf (S \ {c}) K' wB C else 0) ≤
        2 * starWeight conf S K w C := by
      intro C hC
      obtain ⟨hCS, _, hCf⟩ := mem_freeCircuits.1 hC
      have p0 : 0 ≤ ∏ z ∈ C, w z := prod_nonneg fun z hz => h0 z (hCS hz)
      set P := ∏ z ∈ C, w z with hP
      set m := (K'.filter (fun c => S.filter (conf c) ⊆ C)).card with hm
      have eA : (K'.filter (fun c => (S \ N).filter (conf c) ⊆ C)).card = m := by
        rw [hm]; congr 1; exact filter_congr fun c' h => by rw [FA c' h]
      have eB : (K'.filter (fun c' => (S \ {c}).filter (conf c') ⊆ C)).card = m := by
        rw [hm]; congr 1; exact filter_congr fun c' h => by rw [FB c' h]
      have eK : (K.filter (fun c => S.filter (conf c) ⊆ C)).card = m + if N ⊆ C then 1 else 0 := by
        rw [← insert_erase hcK, filter_insert]
        split_ifs with h
        · rw [card_insert_of_notMem (by simp)]
        · rfl
      have hPB : ∏ z ∈ C, wB z = 2 ^ (C ∩ N).card * P := prod_double C N w
      have m0 : (0 : ℝ) < 2 ^ m := by positivity
      unfold starWeight
      rw [eA, eB, eK, hPB, ← hP]
      by_cases hcC : c ∈ C
      · have dis : Disjoint C N := disjoint_left.2 fun y hy hyN =>
          hCf c hcC y hy (mem_filter.1 hyN).2
        have nd : ¬ Disjoint C {c} := by simpa using hcC
        have nsub : ¬ N ⊆ C := fun h => by
          obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < N.card)
          exact disjoint_left.1 dis (h hy) hy
        rw [ite_eq_left dis, ite_eq_right nd, ite_eq_right nsub, prod_update_of_mem hcC]
        have : P = 1 / 2 * ∏ z ∈ C.erase c, w z := by rw [hP, ← mul_prod_erase C w hcC, wc]
        rw [this]
        apply le_of_eq; ring
      · have nd : Disjoint C {c} := by simpa using hcC
        rw [ite_eq_left nd, prod_update_of_notMem hcC, ← hP]
        have hle : (C ∩ N).card ≤ 2 := dc ▸ card_le_card inter_subset_right
        have q : 0 ≤ P * 2 ^ m := mul_nonneg p0 m0.le
        by_cases dis : Disjoint C N
        · have nsub : ¬ N ⊆ C := fun h => by
            obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < N.card)
            exact disjoint_left.1 dis (h hy) hy
          rw [ite_eq_left dis, ite_eq_right nsub, disjoint_iff_inter_eq_empty.1 dis]
          apply le_of_eq; simp; ring
        · rw [ite_eq_right dis]
          by_cases hsub : N ⊆ C
          · rw [ite_eq_left hsub, inter_eq_right.2 hsub, dc]
            apply le_of_eq; ring
          · rw [ite_eq_right hsub]
            have : (C ∩ N).card ≤ 1 := by
              by_contra h
              have : C ∩ N = N := eq_of_subset_of_card_le inter_subset_right (by omega)
              exact hsub (inter_eq_right.1 this)
            have := pow_le_pow_right₀ (one_le_two (α := ℝ)) this
            simp only [add_zero, zero_add]
            nlinarith
    have tot := sum_le_sum key
    rw [sum_add_distrib, ← mul_sum] at tot
    rw [sA] at A
    rw [sB] at B
    linarith

/-- A symmetric relation in which every element has at most `m` partners has a proper colouring
with `m + 1` colours. -/
theorem exists_colouring (rel : L → L → Prop) (hs : ∀ y z, rel y z → rel z y) (m : ℕ)
    (F : Finset L) (h : ∀ z ∈ F, (F.filter (fun y => y ≠ z ∧ rel z y)).card ≤ m) :
    ∃ χ : L → Fin (m + 1), ∀ y ∈ F, ∀ z ∈ F, y ≠ z → rel y z → χ y ≠ χ z := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun y hy => absurd hy (notMem_empty y)⟩
  | insert a F ha ih =>
    obtain ⟨χ, hχ⟩ := ih fun z hz => (card_le_card (filter_subset_filter _ (subset_insert _ _))).trans
      (h z (mem_insert_of_mem hz))
    set B := (F.filter (fun y => rel a y)).image χ with hB
    have hc : B.card < (univ : Finset (Fin (m + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      refine Nat.lt_succ_of_le (card_image_le.trans (le_trans (card_le_card ?_)
        (h a (mem_insert_self _ _))))
      intro y hy
      obtain ⟨hy, hay⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_insert_of_mem hy, fun e => ha (e ▸ hy), hay⟩
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hc
    have hi' : ∀ y ∈ F, rel a y → χ y ≠ i := fun y hy hay e =>
      hi (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hay⟩, e⟩)
    refine ⟨Function.update χ a i, fun y hy z hz hyz hr => ?_⟩
    rcases mem_insert.1 hy with e | hy1 <;> rcases mem_insert.1 hz with e' | hz1
    · exact absurd (e.trans e'.symm) hyz
    · rw [e, Function.update_self, Function.update_of_ne fun h => hyz (e.trans h.symm)]
      exact (hi' z hz1 (e ▸ hr)).symm
    · rw [e', Function.update_self, Function.update_of_ne fun h => hyz (h.trans e'.symm)]
      exact hi' y hy1 (hs _ _ (e' ▸ hr))
    · rw [Function.update_of_ne fun h => ha (by rw [← h]; exact hy1), Function.update_of_ne fun h => ha (by rw [← h]; exact hz1)]
      exact hχ y hy1 z hz1 hyz hr

end FixedSize
