import FixedSize.Decode
import Mathlib.Combinatorics.Hall.Basic

/-!
# Decoding a cycle in both directions

For labels with two hits a circuit is a cycle. In an output `J` its two traversals from a removed
vertex `x` enter every label from opposite ends. The geometric mean of the two inverse
probabilities is therefore a valid weight.
-/

open Finset
open scoped Classical

noncomputable section

namespace FixedSize

variable {α : Type*} (N : α → Finset α)

/-- The number of listed sets at `z` that contain `a`. -/
def dg (opt : α → Finset (Finset α)) (z a : α) : ℕ := ((opt z).filter (fun T => a ∈ T)).card

/-- A cycle: every label has two hits, every removed vertex lies on two labels, and Hall's
condition holds. -/
structure Cycle (J : Finset α) (opt : α → Finset (Finset α)) (U C : Finset α) : Prop where
  conf : Config N J opt U C
  two : ∀ z ∈ C, (U ∩ N z).card = 2
  deg : ∀ a ∈ U, (C.filter (fun z => a ∈ N z)).card = 2
  card : U.card = C.card
  hall : ∀ P ⊆ C, P.card ≤ (P.biUnion fun z => U ∩ N z).card

/-- `e` chooses for each label the end where it is entered. -/
structure Orient (U C : Finset α) (e : α → α) : Prop where
  mem : ∀ z ∈ C, e z ∈ U ∩ N z
  inj : Set.InjOn e C

variable {N}

theorem Cycle.exists_orient {J U C : Finset α} {opt} (h : Cycle N J opt U C) :
    ∃ e, Orient N U C e := by
  let t : C → Finset α := fun z => U ∩ N z
  have hall : ∀ s : Finset C, s.card ≤ (s.biUnion t).card := by
    intro s
    have := h.hall (s.map (Function.Embedding.subtype _)) (by
      intro z hz
      obtain ⟨y, _, rfl⟩ := mem_map.1 hz
      exact y.2)
    rw [card_map] at this
    refine this.trans (card_le_card ?_)
    intro a ha
    obtain ⟨z, hz, haz⟩ := mem_biUnion.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hz
    exact mem_biUnion.2 ⟨y, hy, haz⟩
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨fun z => if hz : z ∈ C then f ⟨z, hz⟩ else z, ⟨fun z hz => ?_, ?_⟩⟩
  · have := hm ⟨z, hz⟩
    simp only [hz, dite_true]
    exact this
  · intro y hy z hz e
    have hy' : y ∈ C := hy
    have hz' : z ∈ C := hz
    simp only [hy', hz', dite_true] at e
    exact congrArg Subtype.val (hf e)

theorem Orient.surj {J U C : Finset α} {opt} {e : α → α} (h : Cycle N J opt U C)
    (o : Orient N U C e) {a : α} (ha : a ∈ U) : ∃ z ∈ C, e z = a := by
  have : C.image e = U := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
      exact (mem_inter.1 (o.mem z hz)).1
    · rw [card_image_of_injOn o.inj, h.card]
  rw [← this] at ha
  obtain ⟨z, hz, e⟩ := mem_image.1 ha
  exact ⟨z, hz, e⟩

/-- The other traversal. -/
theorem Orient.flip {J U C : Finset α} {opt} {e : α → α} (h : Cycle N J opt U C)
    (o : Orient N U C e) : ∃ e', Orient N U C e' ∧ ∀ z ∈ C, U ∩ N z = {e z, e' z} ∧ e z ≠ e' z := by
  have key : ∀ z, ∃ b, z ∈ C → U ∩ N z = {e z, b} ∧ e z ≠ b := by
    intro z
    by_cases hz : z ∈ C
    · obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (h.two z hz)
      have := o.mem z hz
      rw [he] at this
      rcases mem_insert.1 this with e1 | e1
      · exact ⟨b, fun _ => ⟨by rw [he, e1], by rw [e1]; exact hab⟩⟩
      · rw [mem_singleton] at e1
        exact ⟨a, fun _ => ⟨by rw [he, e1, pair_comm], by rw [e1]; exact hab.symm⟩⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose e' he' using key
  refine ⟨e', ⟨fun z hz => ?_, ?_⟩, he'⟩
  · rw [(he' z hz).1]; simp
  · intro y hy z hz hyz
    by_contra hne
    have hy : y ∈ C := hy
    have hz : z ∈ C := hz
    have hyz : e' y = e' z := hyz
    set a := e' y with ha
    have ay : a ∈ U ∩ N y := by rw [(he' y hy).1]; simp [ha]
    have az : a ∈ U ∩ N z := by rw [(he' z hz).1, hyz]; simp
    obtain ⟨w, hw, hwa⟩ := o.surj h (mem_inter.1 ay).1
    have hwN : a ∈ N w := by rw [← hwa]; exact (mem_inter.1 (o.mem w hw)).2
    have hwy : w ≠ y := fun e1 => (he' y hy).2 ((congrArg e e1).symm.trans hwa)
    have hwz : w ≠ z := fun e1 => (he' z hz).2 (((congrArg e e1).symm.trans hwa).trans hyz)
    have hsub : ({w, y, z} : Finset α) ⊆ C.filter (fun z => a ∈ N z) := by
      intro b hb
      simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact mem_filter.2 ⟨hw, hwN⟩
      · exact mem_filter.2 ⟨hy, (mem_inter.1 ay).2⟩
      · exact mem_filter.2 ⟨hz, (mem_inter.1 az).2⟩
    have h3 := card_le_card hsub
    rw [h.deg a (mem_inter.1 ay).1, card_insert_of_notMem (by simp [hwy, hwz]),
      card_pair hne] at h3
    omega

/-- The labels at a removed vertex can be read off from the output. -/
theorem Cycle.labels {J U C : Finset α} {opt} (h : Cycle N J opt U C) {a : α} (ha : a ∈ U) :
    J.filter (fun z => a ∈ N z) = C.filter (fun z => a ∈ N z) := by
  ext z
  simp only [mem_filter]
  exact ⟨fun hz => ⟨h.conf.full a ha z hz.1 hz.2, hz.2⟩, fun hz => ⟨h.conf.sub hz.1, hz.2⟩⟩

theorem walk_aux (J : Finset α) (opt : α → Finset (Finset α)) (p : α → α → ℝ)
    (h0 : ∀ z a, 0 ≤ p z a) (h1 : ∀ z a, p z a * dg opt z a ≤ 1) (x : α)
    (F : Finset (Finset α × Finset α)) (e : Finset α × Finset α → α → α)
    (hF : ∀ q ∈ F, Cycle N J opt q.1 q.2) (hE : ∀ q ∈ F, Orient N q.1 q.2 (e q))
    (hx : ∀ q ∈ F, x ∈ q.1)
    (P : Finset α) (z a : α) (hzP : z ∉ P) (hP : ∀ q ∈ F, P ⊆ q.2) (hz : ∀ q ∈ F, z ∈ q.2)
    (hza : ∀ q ∈ F, e q z = a)
    (known : ∀ q ∈ F, ∀ q' ∈ F, ∀ y ∈ P, q.1 ∩ N y = q'.1 ∩ N y)
    (closed : ∀ q ∈ F, ∀ y ∈ P, ∀ b ∈ q.1 ∩ N y, b ≠ a → b ≠ x → ∀ y' ∈ q.2, b ∈ N y' → y' ∈ P)
    (last : a = x ∨ ∀ q ∈ F, ∀ y ∈ q.2, a ∈ N y → y ∈ insert z P) :
    ∑ q ∈ F, ∏ y ∈ q.2 \ P, p y (e q y) ≤ 1 := by
  induction hn : (J \ P).card using Nat.strong_induction_on generalizing F P z a with
  | _ n ih =>
  have hmaps : ∀ q ∈ F, q.1 ∩ N z ∈ (opt z).filter (fun T => a ∈ T) := fun q hq =>
    mem_filter.2 ⟨(hF q hq).conf.mem_opt z (hz q hq), hza q hq ▸ (hE q hq).mem z (hz q hq)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine le_trans (sum_le_sum (g := fun _ => p z a) fun T _ => ?_) ?_
  swap
  · rw [sum_const, nsmul_eq_mul, mul_comm]; exact h1 z a
  set F' := F.filter (fun q => q.1 ∩ N z = T) with hF'
  have m : ∀ q ∈ F', q ∈ F ∧ q.1 ∩ N z = T := fun q hq => mem_filter.1 hq
  have split : ∀ q ∈ F', ∏ y ∈ q.2 \ P, p y (e q y) =
      p z a * ∏ y ∈ q.2 \ insert z P, p y (e q y) := by
    intro q hq
    have hm : z ∈ q.2 \ P := mem_sdiff.2 ⟨hz q (m q hq).1, hzP⟩
    rw [← mul_prod_erase _ _ hm, hza q (m q hq).1]
    congr 2
    ext y
    simp only [mem_erase, mem_sdiff, mem_insert]
    tauto
  rw [sum_congr rfl split, ← mul_sum]
  refine mul_le_of_le_one_right (h0 z a) ?_
  rcases F'.eq_empty_or_nonempty with he | ⟨q0, hq0⟩
  · rw [he]; simp
  -- the exit of `z`
  obtain ⟨hq0F, hT⟩ := m q0 hq0
  have aT : a ∈ T := hT ▸ hza q0 hq0F ▸ (hE q0 hq0F).mem z (hz q0 hq0F)
  obtain ⟨a', haa, hTa⟩ : ∃ a', a ≠ a' ∧ T = {a, a'} := by
    obtain ⟨b, c, hbc, he⟩ := card_eq_two.1 ((hF q0 hq0F).two z (hz q0 hq0F))
    rw [hT] at he
    rw [he] at aT
    rcases mem_insert.1 aT with e1 | e1
    · exact ⟨c, e1 ▸ hbc, by rw [he, e1]⟩
    · rw [mem_singleton] at e1
      exact ⟨b, e1 ▸ hbc.symm, by rw [he, e1, pair_comm]⟩
  have a'q : ∀ q ∈ F', a' ∈ q.1 ∧ a' ∈ N z := fun q hq => by
    have : a' ∈ q.1 ∩ N z := by rw [(m q hq).2, hTa]; simp
    exact mem_inter.1 this
  -- the next label
  obtain ⟨z', hzz, hlab⟩ : ∃ z', z ≠ z' ∧ J.filter (fun y => a' ∈ N y) = {z, z'} := by
    have h2 := (hF q0 hq0F).deg a' (a'q q0 hq0).1
    rw [← (hF q0 hq0F).labels (a'q q0 hq0).1] at h2
    obtain ⟨b, c, hbc, he⟩ := card_eq_two.1 h2
    have : z ∈ J.filter (fun y => a' ∈ N y) :=
      mem_filter.2 ⟨(hF q0 hq0F).conf.sub (hz q0 hq0F), (a'q q0 hq0).2⟩
    rw [he] at this
    rcases mem_insert.1 this with e1 | e1
    · exact ⟨c, e1 ▸ hbc, by rw [he, e1]⟩
    · rw [mem_singleton] at e1
      exact ⟨b, e1 ▸ hbc.symm, by rw [he, e1, pair_comm]⟩
  have lab : ∀ q ∈ F', ∀ y, y ∈ q.2 → a' ∈ N y → y = z ∨ y = z' := by
    intro q hq y hy ha
    have : y ∈ J.filter (fun y => a' ∈ N y) :=
      mem_filter.2 ⟨(hF q (m q hq).1).conf.sub hy, ha⟩
    rw [hlab] at this
    simpa using this
  have next : ∀ q ∈ F', z' ∈ q.2 ∧ e q z' = a' ∧ a' ∈ N z' := by
    intro q hq
    have hqF := (m q hq).1
    obtain ⟨y, hy, hya⟩ := (hE q hqF).surj (hF q hqF) (a'q q hq).1
    have hyN : a' ∈ N y := by rw [← hya]; exact (mem_inter.1 ((hE q hqF).mem y hy)).2
    rcases lab q hq y hy hyN with rfl | rfl
    · exact absurd ((hza q hqF).symm.trans hya) haa
    · exact ⟨hy, hya, hyN⟩
  have known' : ∀ q ∈ F', ∀ q' ∈ F', ∀ y ∈ insert z P, q.1 ∩ N y = q'.1 ∩ N y := by
    intro q hq q' hq' y hy
    rcases mem_insert.1 hy with rfl | hy
    · rw [(m q hq).2, (m q' hq').2]
    · exact known q (m q hq).1 q' (m q' hq').1 y hy
  have closed' : ∀ q ∈ F', ∀ y ∈ insert z P, ∀ b ∈ q.1 ∩ N y, b ≠ a' → b ≠ x →
      ∀ y' ∈ q.2, b ∈ N y' → y' ∈ insert z P := by
    intro q hq y hy b hb hba hbx y' hy' hby
    have hqF := (m q hq).1
    have ca : b = a → y' ∈ insert z P := fun e1 => by
      rcases last with l | l
      · exact absurd (e1.trans l) hbx
      · exact l q hqF y' hy' (e1 ▸ hby)
    by_cases h' : b = a
    · exact ca h'
    rcases mem_insert.1 hy with rfl | hy
    · rw [(m q hq).2, hTa] at hb
      rcases mem_insert.1 hb with h | h
      · exact absurd h h'
      · exact absurd (mem_singleton.1 h) hba
    · exact mem_insert_of_mem (closed q hqF y hy b hb h' hbx y' hy' hby)
  by_cases hz' : z' ∈ insert z P
  · -- the cycle is complete
    have hz'P : z' ∈ P := (mem_insert.1 hz').resolve_left (Ne.symm hzz)
    have hax : a' = x := by
      by_contra hne
      have := closed q0 hq0F z' hz'P a' (mem_inter.2 ⟨(a'q q0 hq0).1, (next q0 hq0).2.2⟩)
        (Ne.symm haa) hne z (hz q0 hq0F) (a'q q0 hq0).2
      exact hzP this
    have full : ∀ q ∈ F', insert z P = q.2 := by
      intro q hq
      have hqF := (m q hq).1
      refine (hF q hqF).conf.conn _ (insert_subset (hz q hqF) (hP q hqF)) ⟨z, by simp⟩ ?_
      rintro b hb ⟨y, hy, hby⟩ y' hy' hby'
      by_cases hba : b = a'
      · rcases lab q hq y' hy' (hba ▸ hby') with rfl | rfl
        · simp
        · exact hz'
      · exact closed' q hq y hy b (mem_inter.2 ⟨hb, hby⟩) hba (hax ▸ hba) y' hy' hby'
    have uniq : ∀ q ∈ F', q = q0 := by
      intro q hq
      have e2 : q.2 = q0.2 := (full q hq).symm.trans (full q0 hq0)
      have sub : ∀ q ∈ F', ∀ q' ∈ F', q.1 ⊆ q'.1 := by
        intro q hq q' hq' b hb
        obtain ⟨y, hy, hby⟩ := (hF q (m q hq).1).conf.touch b hb
        rw [← full q hq] at hy
        have : b ∈ q.1 ∩ N y := mem_inter.2 ⟨hb, hby⟩
        rw [known' q hq q' hq' y hy] at this
        exact (mem_inter.1 this).1
      exact Prod.ext (Subset.antisymm (sub q hq q0 hq0) (sub q0 hq0 q hq)) e2
    have hs : F' ⊆ {q0} := fun q hq => mem_singleton.2 (uniq q hq)
    refine (sum_le_sum_of_subset_of_nonneg hs
      (fun q _ _ => prod_nonneg fun y _ => h0 _ _)).trans ?_
    rw [sum_singleton, full q0 hq0]
    simp
  · refine ih (J \ insert z P).card ?_ F' (fun q hq => hF q (m q hq).1)
      (fun q hq => hE q (m q hq).1) (fun q hq => hx q (m q hq).1) (insert z P) z' a' hz'
      (fun q hq => insert_subset (hz q (m q hq).1) (hP q (m q hq).1))
      (fun q hq => (next q hq).1) (fun q hq => (next q hq).2.1) known' closed'
      (Or.inr fun q hq y hy ha => ?_) rfl
    · rw [← hn]
      apply card_lt_card
      have hzJ : z ∈ J := (hF q0 hq0F).conf.sub (hz q0 hq0F)
      refine ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _), fun h => ?_⟩
      exact (mem_sdiff.1 (h (mem_sdiff.2 ⟨hzJ, hzP⟩))).2 (mem_insert_self _ _)
    · rcases lab q hq y hy ha with rfl | rfl <;> simp

theorem walk (J : Finset α) (opt : α → Finset (Finset α)) (p : α → α → ℝ)
    (h0 : ∀ z a, 0 ≤ p z a) (h1 : ∀ z a, p z a * dg opt z a ≤ 1) (x z : α)
    (F : Finset (Finset α × Finset α)) (e : Finset α × Finset α → α → α)
    (hF : ∀ q ∈ F, Cycle N J opt q.1 q.2) (hE : ∀ q ∈ F, Orient N q.1 q.2 (e q))
    (hx : ∀ q ∈ F, x ∈ q.1) (hz : ∀ q ∈ F, z ∈ q.2) (hza : ∀ q ∈ F, e q z = x) :
    ∑ q ∈ F, ∏ y ∈ q.2, p y (e q y) ≤ 1 := by
  have := walk_aux J opt p h0 h1 x F e hF hE hx ∅ z x (notMem_empty z) (fun _ _ => empty_subset _)
    hz hza (fun _ _ _ _ y hy => absurd hy (notMem_empty y))
    (fun _ _ y hy => absurd hy (notMem_empty y)) (Or.inl rfl)
  simpa using this

/-- **Two-way decoding.** -/
theorem decode_two (J : Finset α) (opt : α → Finset (Finset α))
    (F : Finset (Finset α × Finset α)) (x : α)
    (hF : ∀ q ∈ F, Cycle N J opt q.1 q.2 ∧ x ∈ q.1) (W : Finset α × Finset α → ℝ)
    (hW : ∀ q ∈ F, W q ^ 2 ≤ ∏ z ∈ q.2, ∏ a ∈ q.1 ∩ N z, (1 / dg opt z a : ℝ)) :
    ∑ q ∈ F, W q ≤ 1 := by
  rcases F.eq_empty_or_nonempty with he | ⟨q0, hq0⟩
  · rw [he]; simp
  obtain ⟨c0, hx0⟩ := hF q0 hq0
  obtain ⟨z, z', hzz, hlab⟩ := card_eq_two.1 (c0.deg x hx0)
  have lab : ∀ q ∈ F, q.2.filter (fun y => x ∈ N y) = {z, z'} := fun q hq => by
    rw [← (hF q hq).1.labels (hF q hq).2, (hF q0 hq0).1.labels hx0, hlab]
  set p : α → α → ℝ := fun z a => 1 / dg opt z a with hp
  have h0 : ∀ z a, 0 ≤ p z a := fun z a => by positivity
  have h1 : ∀ z a, p z a * dg opt z a ≤ 1 := fun z a => by
    simp only [hp]
    rcases Nat.eq_zero_or_pos (dg opt z a) with h | h
    · rw [h]; simp
    · have : (0 : ℝ) < dg opt z a := Nat.cast_pos.2 h
      rw [one_div_mul_cancel this.ne']
  have key : ∀ q, ∃ f g : α → α, q ∈ F → Orient N q.1 q.2 f ∧ Orient N q.1 q.2 g ∧ f z = x ∧
      g z' = x ∧ ∀ y ∈ q.2, ∏ a ∈ q.1 ∩ N y, p y a = p y (f y) * p y (g y) := by
    intro q
    by_cases hq : q ∈ F
    swap
    · exact ⟨id, id, fun h => absurd h hq⟩
    obtain ⟨c, hxq⟩ := hF q hq
    obtain ⟨f, hf⟩ := c.exists_orient
    obtain ⟨g, hg, hfg⟩ := hf.flip c
    have m1 : z ∈ q.2 ∧ x ∈ N z := by
      have : z ∈ q.2.filter (fun y => x ∈ N y) := by rw [lab q hq]; simp
      exact mem_filter.1 this
    have m2 : z' ∈ q.2 ∧ x ∈ N z' := by
      have : z' ∈ q.2.filter (fun y => x ∈ N y) := by rw [lab q hq]; simp
      exact mem_filter.1 this
    have ends (y : α) (hy : y ∈ q.2) (hxy : x ∈ N y) : x = f y ∨ x = g y := by
      have : x ∈ q.1 ∩ N y := mem_inter.2 ⟨hxq, hxy⟩
      rw [(hfg y hy).1] at this
      simpa using this
    have pr : ∀ y ∈ q.2, ∏ a ∈ q.1 ∩ N y, p y a = p y (f y) * p y (g y) := fun y hy => by
      rw [(hfg y hy).1, prod_pair (hfg y hy).2]
    rcases ends z m1.1 m1.2 with h | h
    · rcases ends z' m2.1 m2.2 with h' | h'
      · exact absurd (hf.inj m1.1 m2.1 (h.symm.trans h')) hzz
      · exact ⟨f, g, fun _ => ⟨hf, hg, h.symm, h'.symm, pr⟩⟩
    · rcases ends z' m2.1 m2.2 with h' | h'
      · exact ⟨g, f, fun _ => ⟨hg, hf, h.symm, h'.symm, fun y hy => by rw [pr y hy, mul_comm]⟩⟩
      · exact absurd (hg.inj m1.1 m2.1 (h.symm.trans h')) hzz
  choose f g hfg using key
  have mz (q) (hq : q ∈ F) : z ∈ q.2 ∧ z' ∈ q.2 := by
    have a : z ∈ q.2.filter (fun y => x ∈ N y) := by rw [lab q hq]; simp
    have b : z' ∈ q.2.filter (fun y => x ∈ N y) := by rw [lab q hq]; simp
    exact ⟨(mem_filter.1 a).1, (mem_filter.1 b).1⟩
  have A := walk J opt p h0 h1 x z F f (fun q hq => (hF q hq).1) (fun q hq => (hfg q hq).1)
    (fun q hq => (hF q hq).2) (fun q hq => (mz q hq).1) (fun q hq => (hfg q hq).2.2.1)
  have B := walk J opt p h0 h1 x z' F g (fun q hq => (hF q hq).1) (fun q hq => (hfg q hq).2.1)
    (fun q hq => (hF q hq).2) (fun q hq => (mz q hq).2) (fun q hq => (hfg q hq).2.2.2.1)
  have each : ∀ q ∈ F, W q ≤ (∏ y ∈ q.2, p y (f q y) + ∏ y ∈ q.2, p y (g q y)) / 2 := by
    intro q hq
    have h := hW q hq
    rw [prod_congr rfl (hfg q hq).2.2.2.2, prod_mul_distrib] at h
    have p1 : 0 ≤ ∏ y ∈ q.2, p y (f q y) := prod_nonneg fun _ _ => h0 _ _
    have p2 : 0 ≤ ∏ y ∈ q.2, p y (g q y) := prod_nonneg fun _ _ => h0 _ _
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (∏ y ∈ q.2, p y (f q y) - ∏ y ∈ q.2, p y (g q y))]
  refine (sum_le_sum each).trans ?_
  rw [← sum_div, sum_add_distrib]
  linarith

end FixedSize
