import Std

/-!
Finite reductions for Theorem 3 of Twin-free cliques.
Main statements: Clique4.upperScale and Clique4.lowerScale.
The lower bound takes DegreeInput as a hypothesis.
See README.md for the scope of the reductions.
-/
namespace Clique4

structure Graph (V : Type) where
  e : V → V → Prop
  sym : ∀ {x y}, e x y → e y x
  loop : ∀ x, ¬ e x x

variable {V B : Type}

def Ind (G : Graph V) (s : V → Prop) :=
  ∀ ⦃x y⦄, s x → s y → ¬ G.e x y
def MaxI (G : Graph V) (s : V → Prop) :=
  Ind G s ∧ ∀ x, ¬ s x → ∃ y, s y ∧ G.e x y
def Tri (G : Graph V) (x y z : V) := G.e x y ∧ G.e x z ∧ G.e y z
def Free (G : Graph V) (s : V → Prop) :=
  ∀ ⦃x y z⦄, s x → s y → s z → ¬ Tri G x y z
def K4Free (G : Graph V) :=
  ∀ ⦃a x y z⦄, G.e a x → G.e a y → G.e a z → ¬ Tri G x y z
def TwinsAbsent (G : Graph V) :=
  ∀ x y, (∀ z, G.e x z ↔ G.e y z) → x = y

structure Codes (V B : Type) where
  sees : B → V → Prop
  single : ∀ x, ∃ b, ∀ y, sees b y ↔ y = x
  distinct : ∀ b c, (∀ y, sees b y ↔ sees c y) → b = c
  full : ∃ b, ∀ y, sees b y
  nonempty : ∀ b, ∃ y, sees b y

variable (H : Graph V) (C : Codes V B)
open Sum

def split : Graph (V ⊕ B) where
  e
    | inl x, inl y => H.e x y
    | inr b, inl y | inl y, inr b => C.sees b y
    | inr _, inr _ => False
  sym := by
    intro x y h
    cases x <;> cases y
    · exact H.sym h
    all_goals exact h
  loop := by
    rintro (x|b)
    · exact H.loop x
    · exact id

def extI (s : V → Prop) : V ⊕ B → Prop
  | inl x => s x
  | inr b => ∀ y, s y → ¬ C.sees b y

theorem maximal {s : V → Prop} (h : Ind H s) :
    MaxI (split H C) (extI C s) := by
  classical
  constructor
  · rintro (x|b) (y|c) hx hy
    · exact h hx hy
    · exact hy x hx
    · exact hx y hy
    · exact id
  · rintro (x|b) hn
    · obtain ⟨c,hc⟩ := C.single x
      refine ⟨inr c, ?_, (hc x).mpr rfl⟩
      intro y hy he
      exact hn ((hc y).mp he ▸ hy : s x)
    · apply Classical.byContradiction
      intro bad
      exact hn fun y hy he => bad ⟨inl y,hy,he⟩

theorem unique {t : V ⊕ B → Prop} (ht : MaxI (split H C) t) :
    Ind H (fun x => t (inl x)) ∧ extI C (fun x => t (inl x)) = t := by
  classical
  refine ⟨fun _ _ hx hy => ht.1 hx hy, ?_⟩
  funext u
  cases u with
  | inl => rfl
  | inr b =>
    apply propext
    constructor
    · intro h
      apply Classical.byContradiction
      intro hn
      obtain ⟨x,hx,he⟩ := ht.2 _ hn
      cases x with
      | inl y => exact h y hx he
      | inr => exact False.elim he
    · exact fun hb _ hy => ht.1 hb hy

theorem correspondence (t : V ⊕ B → Prop) :
    MaxI (split H C) t ↔ ∃ s, Ind H s ∧ extI C s = t ∧
      ∀ r, extI C r = t → r = s := by
  constructor
  · intro ht
    obtain ⟨a,b⟩ := unique H C ht
    refine ⟨_,a,b,?_⟩
    intro r hr
    funext x
    exact congrFun hr (inl x)
  · rintro ⟨s,h,rfl,_⟩
    exact maximal H C h

#print axioms correspondence

inductive Walk (G : Graph V) : V → V → Prop
  | here (x) : Walk G x x
  | step {x y z} : G.e x y → Walk G y z → Walk G x z

theorem connected (x y : V ⊕ B) : Walk (split H C) x y := by
  obtain ⟨b,hb⟩ := C.full
  have tail : Walk (split H C) (inr b) y := by
    cases y with
    | inl v => exact .step (y := inl v) (hb v) (.here _)
    | inr c =>
      obtain ⟨v,hv⟩ := C.nonempty c
      exact .step (y := inl v) (hb v) (.step (y := inr c) hv (.here _))
  cases x with
  | inl u => exact .step (y := inr b) (hb u) tail
  | inr d =>
    obtain ⟨u,hu⟩ := C.nonempty d
    exact .step (y := inl u) hu (.step (y := inr b) (hb u) tail)

theorem triangle {x y} (h : H.e x y) :
    ∃ a b c, Tri (split H C) a b c := by
  obtain ⟨b,hb⟩ := C.full
  exact ⟨inr b,inl x,inl y,hb x,hb y,h⟩

theorem separated : TwinsAbsent (split H C) := by
  rintro (x|b) (y|c) h
  · obtain ⟨d,hd⟩ := C.single x
    exact congrArg inl ((hd y).mp ((h (inr d)).mp ((hd x).mpr rfl))).symm
  · obtain ⟨d,hd⟩ := C.single x
    exact False.elim ((h (inr d)).mp ((hd x).mpr rfl))
  · obtain ⟨d,hd⟩ := C.single y
    exact False.elim ((h (inr d)).mpr ((hd y).mpr rfl))
  · exact congrArg inr (C.distinct b c fun z => h (inl z))

theorem noFour (hf : Free H (fun _ => True)) : K4Free (split H C) := by
  rintro (a|a) (x|x) (y|y) (z|z) ax ay az ⟨xy,xz,yz⟩ <;>
    simp only [split] at * <;> try contradiction
  all_goals
    first
    | exact hf (x := x) (y := y) (z := z) trivial trivial trivial ⟨xy,xz,yz⟩
    | exact hf (x := a) (y := x) (z := y) trivial trivial trivial ⟨ax,ay,xy⟩
    | exact hf (x := a) (y := x) (z := z) trivial trivial trivial ⟨ax,az,xz⟩
    | exact hf (x := a) (y := y) (z := z) trivial trivial trivial ⟨ay,az,yz⟩

#print axioms connected
#print axioms triangle
#print axioms separated
#print axioms noFour
end Clique4

/-! ## Deterministic counting by splitting a family -/

namespace Clique4

-- Choose the inclusion exponent by doubling the mass of tests containing x.
theorem chooseBits (d p : Nat) (hp : 0 < p) :
    ∃ b : Nat, d ≤ 4 * (2^b * p) ∧ (b = 0 ∨ 2 * (2^b * p) ≤ d) := by
  suffices ∀ n : Nat, d ≤ 4 * (2^n * p) →
      ∃ b : Nat, d ≤ 4 * (2^b * p) ∧ (b = 0 ∨ 2 * (2^b * p) ≤ d) by
    apply this d
    have := Nat.lt_two_pow_self (n := d)
    have := Nat.mul_le_mul_left (2^d) hp
    omega
  intro n
  induction n with
  | zero => exact fun h => ⟨0,h,.inl rfl⟩
  | succ n ih =>
    intro h
    by_cases q : d ≤ 4 * (2^n * p)
    · exact ih q
    refine ⟨n+1,h,.inr ?_⟩
    rw [Nat.pow_succ, Nat.mul_right_comm]
    omega

-- d is remaining slack, d+p the slack on exclusion, e on inclusion.
theorem combine {u v d p e b T : Nat}
    (h0 : u * (d+p) ≤ T) (h1 : v * e * 16^(b+1) ≤ T)
    (he : d ≤ 2*e) (hb : d ≤ 4*(2^b*p)) (hp : 0 < p) :
    (u+v)*d ≤ T := by
  have scale : 2*(d+p) ≤ 16^(b+1)*p := by
    have h := Nat.mul_le_mul_right p (Nat.pow_le_pow_left (show 2 ≤ 16 by decide) b)
    have g := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (Nat.zero_le b))
    rw [Nat.pow_succ, Nat.mul_right_comm]
    simp only [Nat.pow_zero, Nat.one_mul] at g
    omega
  have z : v*d*(d+p) ≤ T*p := calc
    _ ≤ v*(2*e)*(d+p) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = v*e*(2*(d+p)) := by ac_rfl
    _ ≤ v*e*(16^(b+1)*p) := Nat.mul_le_mul_left _ scale
    _ ≤ T*p := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h1
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d+p by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add T, Nat.mul_right_comm u]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h0) z

#print axioms combine

abbrev Row (V : Type) := V → Prop
abbrev Charges (V : Type) := List (V × Nat)
variable {V : Type}

noncomputable section
open Classical

def mass (F : List (Row V)) (m : Row V → Nat) := (F.map m).sum

def part (x : V) (m : Row V → Nat) (i : Row V) := if i x then m i else 0
def dropX (x : V) (m : Row V → Nat) (i : Row V) := if i x then 0 else m i
def liftX (x : V) (b : Nat) (m : Row V → Nat) (i : Row V) :=
  dropX x m i + 2^b * part x m i

theorem decompose (F : List (Row V)) (x : V) (m : Row V → Nat) (b : Nat) :
    mass F m = mass F (dropX x m) + mass F (part x m) ∧
    mass F (liftX x b m) = mass F (dropX x m) + 2^b * mass F (part x m) := by
  induction F with
  | nil => simp [mass]
  | cons i l ih =>
    simp only [mass,List.map_cons,List.sum_cons,Nat.mul_add] at *
    unfold liftX at *
    by_cases h : i x <;> simp only [dropX,part,h,ite_true,ite_false] at * <;> omega

theorem term {F : List (Row V)} {i : Row V} (hi : i ∈ F) (m : Row V → Nat) :
    m i ≤ mass F m := by
  induction F with
  | nil => contradiction
  | cons j l ih =>
    change m i ≤ m j + mass l m
    rcases List.mem_cons.mp hi with rfl|h
    · omega
    · have := ih h
      omega

def cost (w : Charges V) := (w.map fun a => a.2 + 1).sum
def load (w : Charges V) (i : Row V) :=
  (w.map fun a => if i a.1 then a.2 else 0).sum
def Sub (i s : Row V) := ∀ x, i x → s x
def fits (w : Charges V) (s : Row V) := ∀ x ∈ w.map Prod.fst, s x

-- Each leaf admits a bound for distinct charges supported there.
def Bounded (F : List (Row V)) (M B : Nat) (s : Row V) :=
  ∀ w : Charges V, (w.map Prod.fst).Nodup → fits w s →
    (∀ i ∈ F, Sub i s → 2 ^ load w i < M) → cost w ≤ B

def separates (xs : List V) (D : List (Row V)) :=
  ∀ s ∈ D, ∀ t ∈ D, (∀ x ∈ xs, s x ↔ t x) → s = t

theorem count (F : List (Row V)) (M B : Nat) (xs : List V) (D : List (Row V))
    (w : Charges V) (m : Row V → Nat)
    (nd : D.Nodup) (sep : separates xs D)
    (bd : ∀ s ∈ D, Bounded F M B s)
    (sing : ∀ s ∈ D, ∀ x, s x → (fun y => y = x) ∈ F)
    (dist : (w.map Prod.fst ++ xs).Nodup)
    (ok : ∀ s ∈ D, fits w s)
    (inv : ∀ s ∈ D, ∀ i ∈ F, Sub i s → 2 ^ load w i ≤ m i)
    (small : mass F m < M) :
    D.length * 16^cost w * (M - mass F m) ≤ M * 16^B := by
  induction xs generalizing D w m with
  | nil =>
    cases D with
    | nil => simp
    | cons s l =>
      have hl : l = [] := by
        cases l with
        | nil => rfl
        | cons t l =>
          have eq := sep s (by simp) t (by simp) (by simp)
          simp [eq] at nd
      simp only [List.append_nil] at dist
      have hs : s ∈ s :: l := by simp
      have hc := bd s hs w dist (ok s hs) fun i hi sub =>
        Nat.lt_of_le_of_lt (Nat.le_trans (inv s hs i hi sub) (term hi m)) small
      simp [hl]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_right (show 0 < 16 by decide) hc)
  | cons x xs ih =>
    let A := D.filter (fun s => decide (¬s x))
    let P := D.filter (fun s => decide (s x))
    have ha : ∀ s, s ∈ A ↔ s ∈ D ∧ ¬ s x := by simp [A]
    have hp : ∀ s, s ∈ P ↔ s ∈ D ∧ s x := by simp [P]
    have lens : D.length = A.length + P.length := by
      unfold A P
      clear nd sep bd sing ok inv
      induction D with
      | nil => rfl
      | cons s l ih => by_cases h : s x <;> simp [h,ih] <;> omega
    have ds : (w.map Prod.fst ++ xs).Nodup ∧ x ∉ w.map Prod.fst ++ xs := by
      exact (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp dist)).symm
    have h0 := ih A w (dropX x m) (nd.filter _) (by
      intro s hs t ht eq
      obtain ⟨a,b⟩ := (ha s).mp hs
      obtain ⟨c,d⟩ := (ha t).mp ht
      apply sep s a t c
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · simp [b,d]
      · exact eq y h)
      (fun s h => bd s ((ha s).mp h).1) (fun s h => sing s ((ha s).mp h).1)
      ds.1 (fun s h => ok s ((ha s).mp h).1) (by
        intro s hs i hi sub
        obtain ⟨a,b⟩ := (ha s).mp hs
        have hn : ¬ i x := fun h => b (sub x h)
        simpa [dropX,hn] using inv s a i hi sub)
      (by have := (decompose F x m 0).1; omega)
    rw [lens]
    cases pe : P with
    | nil =>
      simp only [List.length_nil,Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by
        have := (decompose F x m 0).1; omega)) h0
    | cons s l =>
      have hs := (hp s).mp (by simp [pe])
      let p := mass F (part x m)
      let d := M - mass F m
      have pos : 0 < p := by
        have hi := sing s hs.1 x hs.2
        have h := inv s hs.1 _ hi (by rintro y rfl; exact hs.2)
        apply Nat.lt_of_lt_of_le _ (term hi (part x m))
        simp only [part,ite_true]
        exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h
      obtain ⟨b,hb,hb'⟩ := chooseBits d p pos
      have dec := decompose F x m b
      have he : mass F (liftX x b m) < M ∧ d ≤ 2*(M - mass F (liftX x b m)) := by
        unfold d at hb hb' ⊢; unfold p at hb hb'
        rcases hb' with rfl | h
        · simp at dec; omega
        · omega
      let v := (x,b)::w
      have h1 := ih P v (liftX x b m) (nd.filter _) (by
        intro r hr t ht eq
        obtain ⟨a,c⟩ := (hp r).mp hr
        obtain ⟨e,f⟩ := (hp t).mp ht
        apply sep r a t e
        intro y hy
        rcases List.mem_cons.mp hy with rfl|h
        · simp [c,f]
        · exact eq y h)
        (fun r h => bd r ((hp r).mp h).1) (fun r h => sing r ((hp r).mp h).1)
        (by simp [v,ds.1,ds.2]) (by
          intro r hr y hy
          obtain ⟨a,c⟩ := (hp r).mp hr
          rcases List.mem_cons.mp hy with rfl|h
          · exact c
          · exact ok r a y h) (by
          intro r hr i hi sub
          have a := inv r ((hp r).mp hr).1 i hi sub
          by_cases h : i x
          · simpa [v,load,h,Nat.pow_add,liftX,dropX,part] using Nat.mul_le_mul_left (2^b) a
          · simpa [v,load,h,liftX,dropX,part] using a) he.1
      rw [← pe,Nat.add_mul]
      have eq : M - mass F (dropX x m) = d+p := by unfold d p; omega
      rw [eq] at h0
      apply combine h0 _ he.2 hb pos
      have cv : cost v = b+1+cost w := rfl
      rw [cv,Nat.pow_add] at h1
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h1
#print axioms count

theorem family (F D : List (Row V)) (k B : Nat) (xs : List V)
    (dx : xs.Nodup) (nd : D.Nodup) (sep : separates xs D)
    (bd : ∀ s ∈ D, Bounded F (2*k) B s)
    (sing : ∀ s ∈ D, ∀ x, s x → (fun y => y = x) ∈ F)
    (hf : F.length ≤ k) (hk : 0 < k) :
    D.length ≤ 2 * 16^B := by
  have one : mass F (fun _ => 1) = F.length := by
    clear bd sing hf
    induction F with
    | nil => rfl
    | cons i l ih => simp [mass] at *; omega
  have h := count F (2*k) B xs D [] (fun _ => 1) nd sep bd sing
    (by simpa) (by simp [fits]) (by simp [load]) (by omega)
  simp [one,cost] at h
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    _ ≤ D.length * (2*k-F.length) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [Nat.mul_right_comm 2] at h; exact h

#print axioms family
end
end Clique4

/-! ## Ramsey, compression, degree reduction and finite conclusions -/

namespace Clique4
noncomputable section
open Classical
variable {V : Type} (G : Graph V)

def alphaCap (l : List V) (a : Nat) :=
  ∀ t : List V, t.Nodup → t ⊆ l → Ind G (fun x => x ∈ t) → t.length ≤ a

theorem degreeBound (l : List V) (a D : Nat) (nd : l.Nodup) (cap : alphaCap G l a)
    (deg : ∀ x ∈ l, ∀ t : List V, t.Nodup → t ⊆ l →
      (∀ y ∈ t, G.e x y) → t.length ≤ D) :
    l.length ≤ a*(D+1) := by
  induction a generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons x l =>
      have h := cap [x] (by simp) (by simp) (by
        intro u v hu hv
        simp at hu hv
        subst u; subst v; exact G.loop x)
      simp at h
  | succ a ih =>
    cases l with
    | nil => simp
    | cons x l =>
      let N := l.filter fun y => decide (G.e x y)
      let R := l.filter fun y => decide (¬G.e x y)
      have n := List.nodup_cons.mp nd
      have r : R ⊆ l := fun _ h => (List.mem_filter.mp h).1
      have rr : R ⊆ x::l := fun _ h => List.mem_cons_of_mem _ (r h)
      have rest := ih R (n.2.filter _) (by
        intro t dt st it
        have avoid : ∀ y ∈ t, ¬ G.e x y := by
          intro y hy
          simpa using (List.mem_filter.mp (st hy)).2
        have ht := cap (x::t) (List.nodup_cons.mpr
          ⟨fun h => n.1 (r (st h)),dt⟩) (by
            intro y hy
            rcases List.mem_cons.mp hy with h|h
            · simp [h]
            · exact rr (st h)) (by
          intro u v hu hv
          rcases List.mem_cons.mp hu with rfl|p <;> rcases List.mem_cons.mp hv with rfl|q
          · exact G.loop _
          · exact avoid _ q
          · exact fun h => avoid _ p (G.sym h)
          · exact it p q)
        simpa using ht) (fun y hy t dt st => deg y (rr hy) t dt (fun _ h => rr (st h)))
      have near := deg x (by simp) N (n.2.filter _)
        (fun _ h => List.mem_cons_of_mem _ (List.mem_filter.mp h).1)
        (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
      have len : N.length + R.length = l.length := by
        unfold N R
        clear nd cap deg n r rr rest near
        induction l with
        | nil => rfl
        | cons y l ih => by_cases h : G.e x y <;> simp [h] at * <;> omega
      rw [Nat.succ_mul,List.length_cons]
      omega

theorem ramsey (l : List V) (a : Nat) (nd : l.Nodup) (cap : alphaCap G l a)
    (free : K4Free G) : l.length ≤ a*(a*(a+1)+1) := by
  apply degreeBound G l a _ nd cap
  intro x hx t dt st nt
  apply degreeBound G t a _ dt (fun u du su => cap u du (fun _ h => st (su h)))
  intro y hy u du su nu
  apply cap u du (fun _ h => st (su h))
  intro z w hz hw h
  exact free (nt y hy) (nt z (su hz)) (nt w (su hw)) ⟨nu z hz,nu w hw,h⟩

#print axioms ramsey

-- Local integer form of the weighted input. A list of at most k tests
-- covering the independent subsets witnesses i(G[s]) ≤ k.
def LocalEstimate (k B : Nat) :=
  ∀ s : Row V, Free G s → ∀ F : List (Row V), F.length ≤ k →
    (∀ i, Ind G i → Sub i s → i ∈ F) →
    ∀ w : Charges V, (w.map Prod.fst).Nodup → fits w s →
      (∀ i, Ind G i → Sub i s → 2 ^ load w i < 2*k) → cost w ≤ B

def cubic (a : Nat) := a*(a*(a+1)+1)

theorem lower (vertices : List V) (D : List (Row V)) (k B : Nat)
    (dv : vertices.Nodup) (allV : ∀ x, x ∈ vertices)
    (free : K4Free G) (cap : alphaCap G vertices D.length)
    (nd : D.Nodup) (down : ∀ s ∈ D, ∀ i, Sub i s → i ∈ D)
    (inside : ∀ s ∈ D, ∃ a, Sub s (G.e a))
    (few : (D.filter fun s => decide (Ind G s)).length ≤ k)
    (hk : 0 < k) (estimate : LocalEstimate G k B) :
    vertices.length ≤ cubic (2 * 16^B) := by
  let F := D.filter fun s => decide (Ind G s)
  have covers : ∀ s ∈ D, ∀ i, Ind G i → Sub i s → i ∈ F := by
    intro s hs i hi sub
    exact List.mem_filter.mpr ⟨down s hs i sub,decide_eq_true hi⟩
  have bound := family F D k B vertices dv nd
    (fun s _ t _ h => funext fun x => propext (h x (allV x))) (by
      intro s hs w nw fw loads
      obtain ⟨a,ha⟩ := inside s hs
      have tr : Free G s := fun _ _ _ p q r => free (ha _ p) (ha _ q) (ha _ r)
      exact estimate s tr F few (covers s hs) w nw fw fun i hi si =>
        loads i (covers s hs i hi si) si) (by
      intro s hs x hx
      apply covers s hs
      · rintro u v rfl rfl
        exact G.loop _
      · rintro y rfl; exact hx) few hk
  exact ramsey G vertices _ dv
    (fun l dl sl il => Nat.le_trans (cap l dl sl il) bound) free

#print axioms lower

-- Binary index, with the head as the least significant bit.
def code : List V → Row V → Nat
  | [], _ => 0
  | x::xs, s => (if s x then 1 else 0) + 2 * code xs s

def joinR (s r : Row V) : Row V := fun x => s x ∨ r x

theorem codeJoin (l : List V) (s r : Row V) :
    code l (joinR s r) ≤ code l s + code l r ∧
    ((∀ x, s x → ¬ r x) → code l (joinR s r) = code l s + code l r) := by
  induction l with
  | nil => simp [code]
  | cons x l ih =>
    constructor
    · simp only [code, joinR] at *
      by_cases a : s x <;> by_cases b : r x <;> simp [a,b] <;> omega
    · intro h
      have := ih.2 h
      by_cases a : s x
      · simp [code,a,show joinR s r x from .inl a,h x a,this]; omega
      · have : joinR s r x ↔ r x := by simp [joinR,a]
        simp only [code,this,a,ite_false,ih.2 h]; omega

theorem codeEq (l : List V) (s t : Row V) (e : code l s = code l t) :
    ∀ x ∈ l, s x ↔ t x := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [code] at e
    have h : code l s = code l t ∧ (s y ↔ t y) := by
      by_cases a : s y <;> by_cases b : t y <;> simp [a,b] at * <;> omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl|a
    · exact h.2
    · exact ih h.1 x a

def avoids (s : Row V) (a : V) := ∀ y, s y → ¬ G.e a y
def restrictL (l : List V) (p : Row V) := l.filter fun a => decide (p a)
def hits (l : List V) (s : Row V) := (restrictL l (avoids G s)).length
def diffAt (l r : List V) (s : Row V) := hits G l s % 2 ≠ hits G r s % 2
def keep (L A : List V) (s : Row V) :=
  ∃ l r : List V, l ⊆ A ∧ r ⊆ A ∧ diffAt G l r s ∧
    ∀ t, code L t < code L s → ¬ diffAt G l r t

theorem restSub (l : List V) (p : Row V) : restrictL l p ⊆ l :=
  fun _ h => (List.mem_filter.mp h).1

theorem hitsJoin (l : List V) (s t : Row V) :
    hits G (restrictL l (avoids G t)) s = hits G l (joinR s t) := by
  have eq : ∀ a, avoids G (joinR s t) a ↔ avoids G t a ∧ avoids G s a := by
    intro a
    unfold avoids joinR
    grind
  unfold hits restrictL
  rw [List.filter_filter]
  simp [eq,Bool.and_comm]

theorem downward (L A : List V) {s t : Row V} (hs : keep G L A s) (ht : Sub t s) :
    keep G L A t := by
  let u := fun x => s x ∧ ¬ t x
  have eq : joinR t u = s := by
    funext x; apply propext; unfold joinR u; specialize ht x; grind
  have ce := (codeJoin L t u).2 (fun _ a b => b.2 a)
  rw [eq] at ce
  obtain ⟨l,r,hl,hr,h,earlier⟩ := hs
  refine ⟨restrictL l (avoids G u),restrictL r (avoids G u),
    fun _ a => hl (restSub _ _ a),fun _ a => hr (restSub _ _ a),?_,?_⟩
  · simpa only [diffAt,hitsJoin,eq] using h
  · intro v hv
    have := (codeJoin L v u).1
    simpa only [diffAt,hitsJoin] using earlier (joinR v u) (by omega)

theorem splitHits (l : List V) (s : Row V) (x : V) :
    hits G l s = hits G (restrictL l (fun a => G.e a x)) s +
      hits G l (joinR s (fun y => y = x)) := by
  rw [← hitsJoin]
  have e : ∀ a, avoids G (fun y => y = x) a ↔ ¬G.e a x := by simp [avoids]
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : G.e a x <;> by_cases q : avoids G s a <;>
      simp [hits,restrictL,e,h,q] at * <;> omega

theorem inside (L : List V) (allV : ∀ x, x ∈ L) (A : List V) (s : Row V)
    (hs : keep G L A s) : ∃ a ∈ A, Sub s (G.e a) := by
  obtain ⟨l,r,hl,hr,h,earlier⟩ := hs
  by_cases ex : ∃ x, s x
  · obtain ⟨x,hx⟩ := ex
    let t := fun y => s y ∧ y ≠ x
    let u := fun y => y = x
    let p := fun a => G.e a x
    have eq : joinR t u = s := by funext y; apply propext; unfold joinR t u; grind
    have ce := (codeJoin L t u).2 (fun _ a => a.2)
    rw [eq] at ce
    have lt : code L t < code L s := by
      have ne : code L t ≠ code L s := fun he => ((codeEq L t s he x (allV x)).mpr hx).2 rfl
      omega
    have kt : keep G L (restrictL A p) t := by
      refine ⟨restrictL l p,restrictL r p,List.filter_subset _ hl,List.filter_subset _ hr,?_,?_⟩
      · have a := splitHits G l t x
        have b := splitHits G r t x
        change hits G l t = hits G (restrictL l p) t + hits G l (joinR t u) at a
        change hits G r t = hits G (restrictL r p) t + hits G r (joinR t u) at b
        rw [eq] at a b
        have ht := earlier t lt
        unfold diffAt at *
        omega
      · intro v hv
        have a := splitHits G l v x
        have b := splitHits G r v x
        have hv' := earlier v (by omega)
        have hu := earlier (joinR v u) (by have := (codeJoin L v u).1; omega)
        unfold diffAt at *
        unfold p u at *
        omega
    obtain ⟨a,ha,sub⟩ := inside L allV (restrictL A p) t kt
    obtain ⟨mem,he⟩ := List.mem_filter.mp ha
    refine ⟨a,mem,?_⟩
    intro y hy
    by_cases q : y = x
    · subst y; exact of_decide_eq_true he
    · exact sub y ⟨hy,q⟩
  · cases A with
    | nil =>
      have el : l = [] := by simpa using hl
      have er : r = [] := by simpa using hr
      exact False.elim (h (by rw [el,er]))
    | cons a A => exact ⟨a,by simp,fun x hx => False.elim (ex ⟨x,hx⟩)⟩
termination_by code L s

#print axioms downward
#print axioms inside

theorem mapND {W : Type} {l : List V} (nd : l.Nodup) {f : V → W}
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,dl⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,e⟩ := List.mem_map.mp h
      exact ha (inj b (by simp [hb]) a (by simp) e ▸ hb)
    · exact ih dl fun u hu v hv => inj u (by simp [hu]) v (by simp [hv])

def adjoin (x : V) (s : Row V) : Row V := fun y => y = x ∨ s y

def rows : List V → List (Row V)
  | [] => [fun _ => False]
  | x::xs => rows xs ++ (rows xs).map (adjoin x)

theorem rowsLen (l : List V) : (rows l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [rows,ih,Nat.pow_succ]; omega

theorem rowsMem (l : List V) (s : Row V) : s ∈ rows l ↔ ∀ x, s x → x ∈ l := by
  induction l generalizing s with
  | nil =>
    simp [rows]
    exact ⟨fun h => by simp [h],fun h => funext fun x => propext (by simp [h])⟩
  | cons x l ih =>
    rw [rows,List.mem_append,List.mem_map]
    constructor
    · rintro (a|⟨t,ht,rfl⟩) y hy
      · exact List.mem_cons_of_mem _ ((ih s).mp a y hy)
      · exact List.mem_cons.mpr (hy.imp_right ((ih t).mp ht y))
    · intro h
      by_cases a : s x
      · right
        refine ⟨fun y => s y ∧ y ≠ x,(ih _).mpr ?_,?_⟩
        · exact fun y hy => (List.mem_cons.mp (h y hy.1)).resolve_left hy.2
        · funext y; apply propext; unfold adjoin; grind
      · left; apply (ih s).mpr
        intro y hy
        exact (List.mem_cons.mp (h y hy)).resolve_left fun e => a (e ▸ hy)

theorem rowsND {l : List V} (nd : l.Nodup) : (rows l).Nodup := by
  induction l with
  | nil => simp [rows]
  | cons x l ih =>
    obtain ⟨hx,dl⟩ := List.nodup_cons.mp nd
    have no : ∀ s ∈ rows l, ¬ s x := fun s hs h => hx ((rowsMem l s).mp hs x h)
    rw [rows,List.nodup_append]
    refine ⟨ih dl,mapND (ih dl) ?_,?_⟩
    · intro a ha b hb eq
      funext y
      by_cases h : y = x
      · simp [h,no a ha,no b hb]
      · simpa [adjoin,h] using congrFun eq y
    · intro a ha b hb e
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
      exact no a ha (by rw [e]; exact .inl rfl)

def basis (L A : List V) := restrictL (rows L) (keep G L A)

theorem memBasis (L A : List V) (allV : ∀ x, x ∈ L) (s : Row V) :
    s ∈ basis G L A ↔ keep G L A s := by
  simp [basis,restrictL,rowsMem,allV]

theorem detect (L A : List V) (allV : ∀ x, x ∈ L)
    (l r : List V) (hl : l ⊆ A) (hr : r ⊆ A)
    (s : Row V) (h : diffAt G l r s) : ∃ t ∈ basis G L A, diffAt G l r t := by
  by_cases q : ∃ t, code L t < code L s ∧ diffAt G l r t
  · obtain ⟨t,ht,hd⟩ := q
    exact detect L A allV l r hl hr t hd
  · exact ⟨s,(memBasis G L A allV s).mpr
      ⟨l,r,hl,hr,h,fun t ht hd => q ⟨t,ht,hd⟩⟩,h⟩
termination_by code L s

-- The only rank input: distinct subsets of columns disagree in parity
-- on some unrestricted avoidance row.
def TraceSeparation (A : List V) :=
  ∀ p ∈ rows A, ∀ q ∈ rows A, p ≠ q →
    ∃ s, diffAt G (restrictL A p) (restrictL A q) s

theorem enough (L A : List V) (allV : ∀ x, x ∈ L) (da : A.Nodup)
    (rank : TraceSeparation G A) : A.length ≤ (basis G L A).length := by
  let D := basis G L A
  let sig := fun p : Row V => fun s : Row V => s ∈ D ∧ hits G (restrictL A p) s % 2 = 1
  have nd : ((rows A).map sig).Nodup := by
    apply mapND (rowsND da)
    intro p hp q hq e
    apply Classical.byContradiction
    intro ne
    obtain ⟨s,h⟩ := rank p hp q hq ne
    obtain ⟨t,ht,d⟩ := detect G L A allV _ _ (restSub A p) (restSub A q) s h
    have g := congrFun e t
    change t ∈ D at ht
    simp [sig,ht] at g
    unfold diffAt at d
    omega
  have sub : (rows A).map sig ⊆ rows D := by
    intro u hu
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    exact (rowsMem _ _).mpr fun _ h => h.1
  have le := nd.length_le_of_subset sub
  rw [List.length_map,rowsLen,rowsLen] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

#print axioms enough

theorem extendOn (l : List V) (s : Row V) (h : Ind G s) :
    ∃ t, Ind G t ∧ Sub s t ∧ ∀ x ∈ l, ¬t x → ∃ y, t y ∧ G.e x y := by
  induction l generalizing s with
  | nil => exact ⟨s,h,fun _ a => a,by simp⟩
  | cons x l ih =>
    by_cases q : ∃ y, s y ∧ G.e x y
    · obtain ⟨y,hy,e⟩ := q
      obtain ⟨t,it,st,mt⟩ := ih s h
      refine ⟨t,it,st,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|a
      · exact fun _ => ⟨y,st _ hy,e⟩
      · exact mt z a
    · have ii : Ind G (adjoin x s) := by
        rintro u v (rfl|a) (rfl|b) e
        · exact G.loop _ e
        · exact q ⟨_,b,e⟩
        · exact q ⟨_,a,G.sym e⟩
        · exact h a b e
      obtain ⟨t,it,st,mt⟩ := ih _ ii
      refine ⟨t,it,fun _ a => st _ (.inr a),?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|a
      · exact fun hn => False.elim (hn (st _ (.inl rfl)))
      · exact mt z a

-- Distinct pivot indices have different avoidance rows on A.
theorem distinctRows (L A : List V) (allV : ∀ x, x ∈ L) {s t : Row V}
    (hs : keep G L A s) (ht : keep G L A t)
    (e : ∀ a ∈ A, avoids G s a ↔ avoids G t a) : s = t := by
  have same : ∀ l : List V, l ⊆ A → hits G l s = hits G l t := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons x l ih =>
      intro h
      have g := ih (fun _ a => h (List.mem_cons_of_mem _ a))
      have a := e x (h (by simp))
      simp [hits,restrictL] at g
      by_cases b : avoids G t x <;> simp [hits,restrictL,a,b,g]
  obtain ⟨l,r,hl,hr,d,p⟩ := hs
  obtain ⟨u,v,hu,hv,f,q⟩ := ht
  have le : code L s ≤ code L t := by
    apply Nat.le_of_not_gt; intro a
    exact p t a (by unfold diffAt at *; rwa [← same l hl,← same r hr])
  have ge : code L t ≤ code L s := by
    apply Nat.le_of_not_gt; intro a
    exact q s a (by unfold diffAt at *; rwa [same u hu,same v hv])
  exact funext fun x => propext (codeEq L s t (by omega) x (allV x))

theorem fewRows (L A : List V) (allV : ∀ x, x ∈ L) (dl : L.Nodup)
    (ia : Ind G (fun x => x ∈ A)) (M : List (Row V))
    (cover : ∀ m, MaxI G m → m ∈ M) :
    ((basis G L A).filter fun s => decide (Ind G s)).length ≤ M.length := by
  let F := (basis G L A).filter fun s => decide (Ind G s)
  have ex : ∀ s : Row V, ∃ m : Row V, Ind G s →
      m ∈ M ∧ ∀ a ∈ A, avoids G s a ↔ m a := by
    intro s
    by_cases h : Ind G s
    · let u := fun a => s a ∨ (a ∈ A ∧ avoids G s a)
      have iu : Ind G u := by
        rintro x y (a|⟨b,c⟩) (d|⟨e,f⟩) g
        · exact h a d g
        · exact f x a (G.sym g)
        · exact c y d g
        · exact ia b e g
      obtain ⟨m,im,sm,mm⟩ := extendOn G L u iu
      exact ⟨m,fun _ => ⟨cover m ⟨im,fun x => mm x (allV x)⟩,
        fun a ha => ⟨fun b => sm _ (.inr ⟨ha,b⟩),fun b y hy => im b (sm y (.inl hy))⟩⟩⟩
    · exact ⟨s,fun a => False.elim (h a)⟩
  let f := fun s => Classical.choose (ex s)
  have spec : ∀ s ∈ F, keep G L A s ∧ f s ∈ M ∧ ∀ a ∈ A, avoids G s a ↔ f s a := by
    intro s hs
    obtain ⟨a,b⟩ := List.mem_filter.mp hs
    exact ⟨(memBasis G L A allV s).mp a,Classical.choose_spec (ex s) (of_decide_eq_true b)⟩
  have db : (basis G L A).Nodup := (rowsND dl).filter _
  have nd : F.Nodup := db.filter _
  have dm : (F.map f).Nodup := by
    apply mapND nd
    intro s hs t ht eq
    apply distinctRows G L A allV (spec s hs).1 (spec t ht).1
    intro a ha
    rw [(spec s hs).2.2 a ha,(spec t ht).2.2 a ha,eq]
  have sub : F.map f ⊆ M := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
    exact (spec s hs).2.1
  simpa using dm.length_le_of_subset sub

#print axioms fewRows

theorem orderBound (L A : List V) (M : List (Row V)) (B : Nat)
    (dl : L.Nodup) (allV : ∀ x, x ∈ L)
    (da : A.Nodup) (ia : Ind G (fun x => x ∈ A)) (big : alphaCap G L A.length)
    (cover : ∀ m, MaxI G m → m ∈ M)
    (free : K4Free G) (rank : TraceSeparation G A)
    (est : LocalEstimate G M.length B) :
    L.length ≤ cubic (2 * 16^B) := by
  have pos : 0 < M.length := by
    obtain ⟨m,im,_,mm⟩ := extendOn G L _ ia
    exact List.length_pos_of_mem (cover m ⟨im,fun x => mm x (allV x)⟩)
  have size := enough G L A allV da rank
  apply lower G L (basis G L A) M.length B dl allV free
    (fun t dt st it => Nat.le_trans (big t dt st it) size)
    ((rowsND dl).filter _) _ _ (fewRows G L A allV dl ia M cover) pos est
  · intro s hs i sub
    exact (memBasis G L A allV i).mpr (downward G L A ((memBasis G L A allV s).mp hs) sub)
  · intro s hs
    obtain ⟨a,_,h⟩ := inside G L allV A s ((memBasis G L A allV s).mp hs)
    exact ⟨a,h⟩

#print axioms orderBound

-- Replace x by b independent labelled copies. No copy for b=0.
def clones (G : Graph V) : Graph (V × Nat) where
  e x y := G.e x.1 y.1
  sym h := G.sym h
  loop x := G.loop x.1

def block (a : V × Nat) := (List.range a.2).map fun i => (a.1,i)
def expand (w : Charges V) := w.flatMap block

theorem blockMem (a z : V × Nat) : z ∈ block a ↔ z.1 = a.1 ∧ z.2 < a.2 := by
  cases z; simp [block]; grind

theorem projMem (w : Charges V) {z : V × Nat} (hz : z ∈ expand w) :
    z.1 ∈ w.map Prod.fst := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hz
  exact List.mem_map.mpr ⟨a,ha,((blockMem a z).mp h).1.symm⟩

theorem expandND (w : Charges V) (nd : (w.map Prod.fst).Nodup) : (expand w).Nodup := by
  induction w with
  | nil => simp [expand]
  | cons a w ih =>
    obtain ⟨ha,d⟩ := List.nodup_cons.mp nd
    change (block a ++ expand w).Nodup
    refine List.nodup_append.mpr ⟨mapND List.nodup_range ?_,ih d,?_⟩
    · intro i _ j _ e; exact congrArg Prod.snd e
    · rintro z hz _ h rfl
      exact ha (((blockMem a z).mp hz).1 ▸ projMem w h)

theorem expandLen (w : Charges V) :
    cost w = (w.map Prod.fst).length + (expand w).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [cost,expand,block] at *
    omega

theorem fibers (w : Charges V) (i : Row V) :
    (restrictL (expand w) (fun z => i z.1)).length = load w i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : (restrictL (block a) (fun z => i z.1)).length = if i a.1 then a.2 else 0 := by
      by_cases h : i a.1 <;> simp [block,restrictL,List.filter_map,Function.comp_def,h,List.filter_eq_self.mpr (show ∀ x ∈ List.range a.2, (fun _ => true) x = true by simp)]
    unfold restrictL at *
    change (List.filter _ (block a ++ expand w)).length = _
    rw [List.filter_append,List.length_append,e,ih]
    rfl

def projected (t : Row (V × Nat)) : Row V := fun x => ∃ j, t (x,j)
def supported {W : Type} (l : List W) (s : Row W) := ∀ x, s x → x ∈ l

theorem projection (s : Row V) (w : Charges V) (fw : fits w s)
    (t : Row (V × Nat)) (st : supported (expand w) t) (it : Ind (clones G) t) :
    Sub (projected t) s ∧ Ind G (projected t) ∧
    t ∈ rows (restrictL (expand w) (fun z => projected t z.1)) := by
  refine ⟨?_,?_,(rowsMem _ _).mpr ?_⟩
  · rintro x ⟨j,h⟩
    exact fw x (projMem w (st (x,j) h))
  · rintro x y ⟨j,h⟩ ⟨k,g⟩
    exact it h g
  · rintro ⟨x,j⟩ h
    exact List.mem_filter.mpr ⟨st _ h,decide_eq_true (show projected t x from ⟨j,h⟩)⟩

-- Uniform bounded-degree counting input, only for finite induced subgraphs.
def DegreeInput (m B : Nat) :=
  ∀ (W : Type) (H : Graph W) (l : List W), l.Nodup →
    Free H (fun x => x ∈ l) →
    (∀ x ∈ l, ∀ t : List W, t.Nodup → t ⊆ l →
      (∀ y ∈ t, H.e x y) → 2^t.length ≤ m) →
    ∀ C : List (Row W), C.length ≤ m →
      (∀ i, Ind H i → supported l i → i ∈ C) → l.length ≤ B

theorem unweighted {m B : Nat} (input : DegreeInput m B) (l : List V) (nd : l.Nodup)
    (tr : Free G (fun x => x ∈ l)) (C : List (Row V)) (few : C.length ≤ m)
    (cov : ∀ i, Ind G i → supported l i → i ∈ C) : l.length ≤ B := by
  refine input V G l nd tr ?_ C few cov
  intro x hx t dt st nt
  have sub : rows t ⊆ C := by
    intro i hi
    have si := (rowsMem t i).mp hi
    apply cov i _ (fun y hy => st (si y hy))
    intro y z hy hz e
    exact tr hx (st (si y hy)) (st (si z hz)) ⟨nt y (si y hy),nt z (si z hz),e⟩
  rw [← rowsLen]
  exact Nat.le_trans ((rowsND dt).length_le_of_subset sub) few

theorem flatBound {W : Type} (l : List V) (f : V → List W) (m : Nat)
    (h : ∀ i ∈ l, (f i).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem memRest (l : List V) (p : Row V) (x : V) : x ∈ restrictL l p ↔ x ∈ l ∧ p x := by simp [restrictL]

theorem weighted {k B : Nat} (input : DegreeInput (k*(2*k)) B) :
    LocalEstimate G k (B+B) := by
  intro s tr F few cov w nd fw loads
  rw [expandLen]
  apply Nat.add_le_add
  · have le : k ≤ k*(2*k) := by
      cases k with
      | zero => simp
      | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
    exact unweighted G input _ nd
      (fun x y z a b c => tr (fw x a) (fw y b) (fw z c))
      F (Nat.le_trans few le) (fun i hi si => cov i hi fun x h => fw x (si x h))
  · let Q := restrictL F (fun i => Ind G i ∧ Sub i s)
    let choices := fun i : Row V => rows (restrictL (expand w) (fun z => i z.1))
    have n : Q.length ≤ k := Nat.le_trans (List.length_filter_le _ _) few
    have le : (Q.flatMap choices).length ≤ k*(2*k) := by
      apply Nat.le_trans (flatBound Q choices (2*k) _) (Nat.mul_le_mul_right _ n)
      intro i hi
      have h : Ind G i ∧ Sub i s := ((memRest _ _ _).mp hi).2
      unfold choices
      rw [rowsLen,fibers]
      exact Nat.le_of_lt (loads i h.1 h.2)
    apply unweighted (clones G) input _ (expandND w nd) _ _ le
    · intro t it st
      obtain ⟨sub,ind,mem⟩ := projection G s w fw t st it
      exact List.mem_flatMap.mpr ⟨projected t,(memRest _ _ _).mpr
        ⟨cov _ ind sub,ind,sub⟩,mem⟩
    · intro x y z hx hy hz tri
      exact tr (fw _ (projMem w hx)) (fw _ (projMem w hy)) (fw _ (projMem w hz)) tri

#print axioms weighted

theorem splitLen (l : List V) (p : Row V) :
    (restrictL l p).length + (restrictL l (fun x => ¬p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [restrictL,h] at * <;> omega

theorem fill (l required : List V) (d : l.Nodup) (sub : required ⊆ l)
    (b : Nat) (lo : required.length ≤ b) (hi : b ≤ l.length) :
    ∃ t : List V, t.Nodup ∧ t.length = b ∧ required ⊆ t ∧ t ⊆ l := by
  let p := fun x => x ∈ required
  let u := restrictL l p
  let v := restrictL l (fun x => ¬p x)
  have du : u.Nodup := d.filter _
  have dv : v.Nodup := d.filter _
  have su : u ⊆ required := fun _ h => ((memRest l p _).mp h).2
  have n := du.length_le_of_subset su
  have len : u.length + v.length = l.length := splitLen l p
  let r := v.take (b-u.length)
  have sr : r ⊆ v := (List.take_sublist _ _).subset
  refine ⟨u ++ r,List.nodup_append.mpr ⟨du,dv.sublist (List.take_sublist _ _),?_⟩,
    ?_,?_,?_⟩
  · intro x hx y hy e
    subst y
    exact ((memRest _ _ _).mp (sr hy)).2 (su hx)
  · simp [r]; omega
  · intro x hx
    exact List.mem_append.mpr (.inl ((memRest _ _ _).mpr ⟨sub hx,hx⟩))
  · intro x hx
    rcases List.mem_append.mp hx with a|a
    · exact restSub _ _ a
    · exact restSub _ _ (sr a)

theorem codesExist (L : List V) (dl : L.Nodup) (allV : ∀ x, x ∈ L) (x₀ : V)
    (b : Nat) (lo : L.length+1 ≤ b) (hi : b < 2^L.length) :
    Nonempty (Codes V (Fin b)) := by
  let valid := fun s : Row V => ∃ x, s x
  let pool := restrictL (rows L) valid
  let bad := restrictL (rows L) (fun s => ¬valid s)
  let empty : Row V := fun _ => False
  have db : bad.Nodup := (rowsND dl).filter _
  have sb : bad ⊆ [empty] := by
    intro s hs
    have a : ¬valid s := ((memRest _ _ _).mp hs).2
    exact List.mem_singleton.mpr (funext fun x => propext
      ⟨fun h => a ⟨x,h⟩,fun h => False.elim h⟩)
  have small : bad.length ≤ 1 := db.length_le_of_subset sb
  have len : pool.length + bad.length = 2^L.length := by
    rw [← rowsLen]; exact splitLen _ _
  let one := fun x : V => fun y => y = x
  let full : Row V := fun _ => True
  let needed := full :: L.map one
  have sub : needed ⊆ pool := by
    intro s hs
    apply (memRest _ _ _).mpr
    refine ⟨(rowsMem _ _).mpr (fun x _ => allV x),?_⟩
    rcases List.mem_cons.mp hs with rfl|a
    · exact ⟨x₀,trivial⟩
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
      exact ⟨x,rfl⟩
  obtain ⟨t,dt,eq,st,tp⟩ := fill pool needed ((rowsND dl).filter _) sub b
    (by simpa [needed]) (by omega)
  subst b
  refine ⟨⟨t.get,?_,?_,?_,?_⟩⟩
  · intro x
    obtain ⟨i,e⟩ := List.get_of_mem (st (show one x ∈ needed from
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,allV x,rfl⟩)))
    exact ⟨i,fun y => by rw [e]⟩
  · intro i j h
    apply Fin.ext
    apply dt.getElem_inj.mp
    exact funext fun y => propext (h y)
  · obtain ⟨i,e⟩ := List.get_of_mem (st (show full ∈ needed from by simp [needed]))
    exact ⟨i,fun y => by rw [e]; trivial⟩
  · intro i
    exact ((memRest _ _ _).mp (tp (t.get_mem i))).2

#print axioms codesExist

def enumerates {W : Type} (l : List W) (p : W → Prop) :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ p x

theorem upper (L : List V) (dl : L.Nodup) (allV : ∀ x, x ∈ L)
    (tr : Free G (fun _ => True)) {x y : V} (edge : G.e x y)
    (b : Nat) (lo : L.length+1 ≤ b) (hi : b < 2^L.length)
    (I : List (Row V)) (ei : enumerates I (Ind G)) :
    ∃ H : Graph (V ⊕ Fin b), TwinsAbsent H ∧ K4Free H ∧
      (∀ a c, Walk H a c) ∧ (∃ a c d, Tri H a c d) ∧
      ∃ M, enumerates M (MaxI H) ∧ M.length = I.length := by
  obtain ⟨C⟩ := codesExist L dl allV x b lo hi
  refine ⟨split G C,separated G C,noFour G C tr,connected G C,triangle G C edge,
    I.map (extI C),⟨mapND ei.1 ?_,?_⟩,List.length_map _⟩
  · intro s _ t _ h
    exact funext fun a => congrFun h (.inl a)
  · intro m
    constructor
    · intro hm
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
      exact maximal G C ((ei.2 s).mp hs)
    · intro hm
      obtain ⟨a,c⟩ := unique G C hm
      exact List.mem_map.mpr ⟨_,(ei.2 _).mpr a,c⟩

#print axioms upper

-- The unrestricted parity input from the trace argument is needed
-- only on a largest independent set, and only for distinct columns.
def RankInput (A : List V) :=
  (∀ a ∈ A, ∀ b ∈ A, (∀ z, G.e a z ↔ G.e b z) → a = b) → TraceSeparation G A

-- Select an inclusion-minimal neighbourhood on which the columns disagree.
theorem codeMono (l : List V) (p q : Row V) (h : ∀ x, p x → q x) :
    code l p ≤ code l q := by
  induction l with
  | nil => simp [code]
  | cons a l ih =>
    by_cases b : p a
    · simp [code,b,h a b]; omega
    · by_cases c : q a <;> simp [code,b,c] <;> omega

theorem leastDisagreement (L A : List V) (p q : Row V)
    (x : V) (hx : x ∈ A) (d : ¬ (p x ↔ q x)) :
    ∃ a ∈ A, ¬ (p a ↔ q a) ∧ ∀ b ∈ A, ¬ (p b ↔ q b) →
      code L (G.e a) ≤ code L (G.e b) := by
  by_cases small : ∃ b ∈ A, ¬ (p b ↔ q b) ∧ code L (G.e b) < code L (G.e x)
  · obtain ⟨b,hb,db,lt⟩ := small
    exact leastDisagreement L A p q b hb db
  · exact ⟨x,hx,d,fun b hb db => Nat.le_of_not_gt fun h => small ⟨b,hb,db,h⟩⟩
termination_by code L (G.e x)

theorem oneDifference (p q s : Row V) (x : V) (a : avoids G s x)
    (u : p x) (v : ¬ q x) (l : List V) (nd : l.Nodup)
    (same : ∀ b ∈ l, avoids G s b → b ≠ x → (p b ↔ q b)) :
    hits G (restrictL l p) s =
      hits G (restrictL l q) s + (if x ∈ l then 1 else 0) := by
  induction l with
  | nil => simp [hits,restrictL]
  | cons b l ih =>
    obtain ⟨out,dl⟩ := List.nodup_cons.mp nd
    have e := ih dl (fun c h => same c (List.mem_cons_of_mem _ h))
    unfold hits restrictL at e ⊢
    rw [List.filter_filter,List.filter_filter] at e
    by_cases bx : b = x
    · subst b
      simp [out] at e
      simp [u,v,a,e]
    · have xb := Ne.symm bx
      by_cases ab : avoids G s b
      · have r := same b (by simp) ab bx
        by_cases pb : p b
        · simp [pb,r.mp pb,ab,xb]; omega
        · simp [pb,mt r.mpr pb,xb,e]
      · by_cases pb : p b <;> by_cases qb : q b <;> simp [pb,qb,ab,xb,e]

theorem rankInput (L A : List V) (allV : ∀ x, x ∈ L) (da : A.Nodup) :
    RankInput G A := by
  intro distinct p hp q hq ne
  have ex : ∃ x ∈ A, ¬ (p x ↔ q x) := by
    apply Classical.byContradiction
    intro no
    apply ne
    funext x
    apply propext
    by_cases h : x ∈ A
    · exact Classical.byContradiction fun n => no ⟨x,h,n⟩
    · exact ⟨fun a => (h ((rowsMem A p).mp hp x a)).elim,
             fun a => (h ((rowsMem A q).mp hq x a)).elim⟩
  obtain ⟨x,hx,d⟩ := ex
  obtain ⟨a,ha,di,least⟩ := leastDisagreement G L A p q x hx d
  let s := fun z => ¬ G.e a z
  have av : avoids G s a := fun _ h => h
  have same : ∀ b ∈ A, avoids G s b → b ≠ a → (p b ↔ q b) := by
    intro b hb ab ba
    apply Classical.byContradiction
    intro db
    have sub : ∀ z, G.e b z → G.e a z :=
      fun z bz => Classical.byContradiction fun az => ab z az bz
    have eq := Nat.le_antisymm (codeMono L _ _ sub) (least b hb db)
    exact ba (distinct b hb a ha fun z => codeEq L _ _ eq z (allV z))
  refine ⟨s,?_⟩
  unfold diffAt
  by_cases h : p a
  · have e := oneDifference G p q s a av h (fun t => di (iff_of_true h t)) A da same
    rw [ite_eq_left ha] at e
    omega
  · have t : q a := Classical.byContradiction fun t => di (iff_of_false h t)
    have e := oneDifference G q p s a av t h A da (fun b hb ab ba => (same b hb ab ba).symm)
    rw [ite_eq_left ha] at e
    omega

#print axioms rankInput

theorem finiteLower (L A : List V) (M : List (Row V)) (B : Nat)
    (dl : L.Nodup) (allV : ∀ x, x ∈ L)
    (da : A.Nodup) (ia : Ind G (fun x => x ∈ A)) (big : alphaCap G L A.length)
    (em : enumerates M (MaxI G)) (tw : TwinsAbsent G) (free : K4Free G)
    (rank : RankInput G A) (input : DegreeInput (M.length * (2*M.length)) B) :
    L.length ≤ cubic (2 * 16^(B+B)) :=
  orderBound G L A M _ dl allV da ia big (fun m => (em.2 m).mpr) free
    (rank fun a _ b _ => tw a b) (weighted G input)

#print axioms finiteLower
end
end Clique4

namespace Clique4

theorem logMono {x y : Nat} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases z : x = 0
  · subst x; exact Nat.zero_le _
  · exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (Nat.lt_of_le_of_lt h Nat.lt_log2_self))

theorem logOrder {n B : Nat} (h : n ≤ cubic (2 * 16^(B+B))) :
    n.log2 ≤ 24*B+6 := by
  let a := 2 * 16^(B+B)
  have ha : 0 < a := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have p : cubic a ≤ (2*a)^3 := by
    have q : a*(a+1)+1 ≤ (2*a)*(2*a) := by
      have := Nat.mul_le_mul_left a (show 1 ≤ a from ha)
      have eq : 2*a*(2*a) = 4*(a*a) := by change _ = (2*2)*(a*a); ac_rfl
      rw [eq,Nat.mul_add,Nat.mul_one]
      omega
    rw [show (2*a)^3 = (2*a)*((2*a)*(2*a)) by rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm]]
    exact Nat.mul_le_mul (by omega) q
  have eq : (2*a)^3 = 2^(24*B+6) := by
    have t : 2*a = 2^(2+4*(B+B)) := by rw [Nat.pow_add,Nat.pow_mul]; unfold a; rw [← Nat.mul_assoc]
    rw [t,← Nat.pow_mul,show (2+4*(B+B))*3 = 24*B+6 by omega]
  rw [eq] at p
  simpa only [Nat.log2_two_pow] using logMono (Nat.le_trans h p)

-- A squared, integer-log version of the inversion. C ≤ a is harmless
-- for fixed C and growing a = 1 + floor(log₂ k).
theorem invertOrder {n a C : Nat} (ha : 2 ≤ a) (hc : 1 ≤ C) (large : C ≤ a)
    (h : n.log2 ≤ 24 * (C * a^2 / a.log2^2) + 6) :
    n.log2 * n.log2.log2^2 ≤ 3630 * C * a^2 := by
  let e := a.log2
  have ep : 1 ≤ e := logMono ha
  have el : e ≤ a := by
    have := Nat.lt_two_pow_self (n := e)
    have h' : 2^e ≤ a := Nat.log2_self_le (by omega)
    omega
  have small : e^2 ≤ C*a^2 := Nat.le_trans (Nat.pow_le_pow_left el 2)
    (Nat.le_mul_of_pos_left _ hc)
  have scaled : n.log2 * e^2 ≤ 30 * (C*a^2) := by
    have j := Nat.mul_le_mul_right (e^2) h
    change n.log2 * e^2 ≤ (24 * (C * a^2 / e^2) + 6) * e^2 at j
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (_ / _)] at j
    have := Nat.mul_div_le (C*a^2) (e^2)
    omega
  have nl : n.log2 ≤ 2^(11*e) := calc
    _ ≤ n.log2 * e^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos ep)
    _ ≤ 30 * (C*a^2) := scaled
    _ ≤ 2^5 * (2^(e+1) * (2^(e+1))^2) := by
      have u : a ≤ 2^(e+1) := Nat.le_of_lt Nat.lt_log2_self
      exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul (Nat.le_trans large u) (Nat.pow_le_pow_left u _))
    _ ≤ _ := by
      rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have ll := logMono nl
  rw [Nat.log2_two_pow] at ll
  calc
    _ ≤ n.log2 * (11*e)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ll 2)
    _ = 121 * (n.log2 * e^2) := by rw [Nat.mul_pow,show 11^2 = 121 by decide]; ac_rfl
    _ ≤ 121 * (30*(C*a^2)) := Nat.mul_le_mul_left _ scaled
    _ = _ := by rw [← Nat.mul_assoc,← Nat.mul_assoc]

theorem lowerScale {V : Type} (G : Graph V) (L A : List V) (M : List (Row V))
    (dl : L.Nodup) (allV : ∀ x, x ∈ L)
    (da : A.Nodup) (ia : Ind G (fun x => x ∈ A)) (big : alphaCap G L A.length)
    (em : enumerates M (MaxI G)) (tw : TwinsAbsent G) (free : K4Free G)
    (C : Nat) (hc : 1 ≤ C)
    (ha : 2 ≤ M.length.log2+1) (large : C ≤ M.length.log2+1)
    (input : DegreeInput (M.length * (2*M.length))
      (C*(M.length.log2+1)^2 / (M.length.log2+1).log2^2)) :
    L.length.log2 * L.length.log2.log2^2 ≤ 3630 * C * (M.length.log2+1)^2 :=
  invertOrder ha hc large (logOrder (finiteLower G L A M _ dl allV da ia big em tw free (rankInput G L A allV da) input))

#print axioms lowerScale

def ceilingBits (n : Nat) := (n-1).log2+1

theorem upperScale {V : Type} (G : Graph V) (L : List V) (n C : Nat) (hn : 17 ≤ n)
    (dl : L.Nodup) (allV : ∀ x, x ∈ L) (size : L.length = ceilingBits n)
    (tr : Free G (fun _ => True)) (I : List (Row V)) (ei : enumerates I (Ind G))
    (small : I.length < 2^L.length)
    (bound : I.length.log2^2 ≤ C * L.length * L.length.log2^2) :
    ∃ b, L.length + b = n ∧ ∃ H : Graph (V ⊕ Fin b), TwinsAbsent H ∧ K4Free H ∧
      (∀ a c, Walk H a c) ∧ (∃ a c d, Tri H a c d) ∧
      ∃ M, enumerates M (MaxI H) ∧ M.length = I.length ∧
        M.length.log2^2 ≤ 8*C*n.log2*n.log2.log2^2 := by
  have edge : ∃ x y, G.e x y := by
    apply Classical.byContradiction
    intro no
    have sub : rows L ⊆ I := fun s _ => (ei.2 s).mpr (fun x y _ _ h => no ⟨x,y,h⟩)
    have h := (rowsND dl).length_le_of_subset sub
    rw [rowsLen] at h
    omega
  obtain ⟨x,y,xy⟩ := edge
  have lg : 4 ≤ (n-1).log2 := logMono (show 16 ≤ n-1 by omega)
  have ex : ∀ j : Nat, 4 ≤ j → 2*(j+1) ≤ 2^j := by
    intro j h
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases a : 4 ≤ j
      · rw [Nat.pow_succ]; specialize ih a; omega
      · have : j = 3 := by omega
        subst j; decide
  unfold ceilingBits at size
  have lo : L.length + 1 ≤ n - L.length := by
    have := ex _ lg
    have := Nat.log2_self_le (n := n-1) (by omega)
    omega
  have hi : n-L.length < 2^L.length := by
    rw [size]
    have := Nat.lt_log2_self (n := n-1)
    omega
  obtain ⟨H,t,f,c,r,M,m,e⟩ := upper G L dl allV tr xy _ lo hi I ei
  refine ⟨_,by omega,H,t,f,c,r,M,m,e,?_⟩
  rw [e]
  have mono := logMono (show n-1 ≤ n by omega)
  have a : L.length ≤ 2*n.log2 := by omega
  have b : L.length.log2 ≤ 2*n.log2.log2 := by
    have u := Nat.lt_log2_self (n := n.log2)
    have p : 1 ≤ n.log2.log2 := logMono (show 2 ≤ n.log2 by omega)
    have z : L.length < 2^(n.log2.log2+1+1) := by rw [Nat.pow_succ]; omega
    have := (Nat.log2_lt (show L.length ≠ 0 by omega)).mpr z
    omega
  calc
    _ ≤ _ := bound
    _ ≤ C*(2*n.log2)*(2*n.log2.log2)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C a) (Nat.pow_le_pow_left b 2)
    _ = _ := by
      rw [Nat.mul_pow,show 8 = 2*2^2 by decide]
      ac_rfl

#print axioms upperScale
end Clique4

namespace Clique4
variable {V : Type} (G : Graph V)

theorem maximalMeaning (s : Row V) :
    MaxI G s ↔ Ind G s ∧ ∀ t, Ind G t → Sub s t → Sub t s := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro t it st x hx
    apply Classical.byContradiction
    intro no
    obtain ⟨y,hy,e⟩ := h.2 x no
    exact it hx (st y hy) e
  · rintro ⟨is,maxi⟩
    refine ⟨is,?_⟩
    intro x hx
    apply Classical.byContradiction
    intro no
    have it : Ind G (adjoin x s) := by
      rintro u v (rfl|a) (rfl|b) e
      · exact G.loop _ e
      · exact no ⟨_,b,e⟩
      · exact no ⟨_,a,G.sym e⟩
      · exact is a b e
    exact hx (maxi _ it (fun _ a => .inr a) _ (.inl rfl))

theorem supports (L : List V) (M : List (Row V)) (dl : L.Nodup)
    (allV : ∀ x, x ∈ L) (em : enumerates M (MaxI G)) (tw : TwinsAbsent G) :
    L.length ≤ 2^M.length := by
  let f := fun x : V => fun m : Row V => m ∈ M ∧ m x
  have sep : ∀ x y, f x = f y → ∀ z, G.e x z → G.e y z := by
    intro x y eq z e
    apply Classical.byContradiction
    intro no
    have i : Ind G (fun u => u = y ∨ u = z) := by
      rintro u v (rfl|rfl) (rfl|rfl)
      · exact G.loop _
      · exact no
      · exact fun h => no (G.sym h)
      · exact G.loop _
    obtain ⟨m,im,sub,mm⟩ := extendOn G L _ i
    have fy : f y m := ⟨(em.2 m).mpr ⟨im,fun u => mm u (allV u)⟩,sub _ (.inl rfl)⟩
    have fx : f x m := eq.symm ▸ fy
    exact im fx.2 (sub _ (.inr rfl)) e
  have nd : (L.map f).Nodup := mapND dl (fun x _ y _ eq =>
    tw x y fun z => ⟨sep x y eq z,sep y x eq.symm z⟩)
  have sub : L.map f ⊆ rows M := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact (rowsMem _ _).mpr fun _ h => h.1
  simpa only [List.length_map,rowsLen] using nd.length_le_of_subset sub

#print axioms maximalMeaning
#print axioms supports
end Clique4
