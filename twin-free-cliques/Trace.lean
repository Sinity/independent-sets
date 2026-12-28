import Std

/-! Cambie–Wagner 15. Finite sets are extensional predicates. -/
namespace CW15
open Classical
noncomputable section
abbrev Set (V : Type) := V → Prop
class Small (V : Type) : Prop where
  cover : ∃ l : List V, ∀ x, x ∈ l

variable {V W : Type}
def sub (A B : Set V) := ∀ ⦃x⦄, A x → B x
def add (x : V) (A : Set V) : Set V := fun y => y = x ∨ A y
def cut (A B : Set V) : Set V := fun x => A x ∧ B x
def diff (A B : Set V) : Set V := fun x => A x ∧ ¬ B x
def nilS : Set V := fun _ => False
def img (A : Set V) (f : V → W) : Set W := fun y => ∃ x, A x ∧ f x = y

private theorem covers (l : List V) :
    ∃ t : List (Set V), ∀ A, sub A (· ∈ l) → A ∈ t := by
  induction l with
  | nil =>
    refine ⟨[nilS], fun A h => ?_⟩
    have e : A = nilS := by funext x; exact propext ⟨fun a => by simpa using h a, False.elim⟩
    simp [e]
  | cons x l ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨t ++ t.map (add x), fun A a => ?_⟩
    have m := h (fun y => A y ∧ y ≠ x) (by
      intro y p
      exact (List.mem_cons.mp (a p.1)).resolve_left p.2)
    rw [List.mem_append]
    by_cases b : A x
    · right
      refine List.mem_map.mpr ⟨_,m,?_⟩
      funext y; simp only [add]; grind
    · left
      have e : (fun y => A y ∧ y ≠ x) = A := by funext y; grind
      rwa [e] at m

instance [Small V] : Small (Set V) where
  cover := by
    obtain ⟨l,h⟩ := Small.cover (V := V)
    obtain ⟨t,g⟩ := covers l
    exact ⟨t, fun A => g A (fun {x} _ => h x)⟩

private theorem clean (l : List V) :
    ∃ t : List V, t.Nodup ∧ ∀ x, x ∈ t ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons x l ih =>
    obtain ⟨t,h,m⟩ := ih
    by_cases b : x ∈ t
    · exact ⟨t,h,by intro y; simp only [List.mem_cons]; grind⟩
    · exact ⟨x::t, List.nodup_cons.mpr ⟨b,h⟩,by simp [m]⟩

variable [Small V] [Small W]
theorem enumEx (A : Set V) :
    ∃ t : List V, t.Nodup ∧ ∀ x, x ∈ t ↔ A x := by
  obtain ⟨l,h⟩ := Small.cover (V := V)
  obtain ⟨t,d,m⟩ := clean (l.filter (fun x => decide (A x)))
  exact ⟨t,d,by simp [m,h]⟩

def elts (A : Set V) := choose (enumEx A)
def size (A : Set V) := (elts A).length
theorem nd (A : Set V) : (elts A).Nodup := (choose_spec (enumEx A)).1
@[simp] theorem mem (A : Set V) (x : V) : x ∈ elts A ↔ A x :=
  (choose_spec (enumEx A)).2 x

omit [Small V] in
private theorem len {l t : List V} (d : l.Nodup) (h : l ⊆ t) : l.length ≤ t.length := by
  induction l generalizing t with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have m := h (List.mem_cons_self (a := x) (l := l))
    have i := ih b (t := t.erase x) (by
      intro y p
      exact (List.mem_erase_of_ne (by grind : y ≠ x)).mpr (h (by simp [p])))
    rw [List.length_erase_of_mem m] at i
    have := List.length_pos_of_mem m
    simp; omega

theorem count {A : Set V} {l : List V} (d : l.Nodup) (m : ∀ x, x ∈ l ↔ A x) :
    size A = l.length := by
  exact Nat.le_antisymm (len (nd A) (by intro x; simp [m]))
    (len d (by intro x; simp [m]))

theorem mono {A B : Set V} (h : sub A B) : size A ≤ size B :=
  len (nd A) (by intro x; simpa using @h x)

theorem plus {A : Set V} {x} (h : ¬ A x) : size (add x A) = size A + 1 :=
  count (l := x :: elts A) (by simp [h,nd]) (by simp [add])

theorem strict {A B : Set V} (h : sub A B) {x} (b : B x) (a : ¬ A x) :
    size A < size B := by
  have i : sub (add x A) B := by intro y p; rcases p with rfl|u; exact b; exact h u
  have := mono i
  rw [plus a] at this
  exact this

theorem maximum {A : Set V} (h : ∃ x, A x) (f : V → Nat) :
    ∃ x, A x ∧ ∀ y, A y → f y ≤ f x := by
  obtain ⟨x,h⟩ := h
  have e : elts A ≠ [] := fun e => by have := (mem A x).mpr h; simp [e] at this
  exact ⟨_, (mem A _).mp (List.maxOn_mem (f := f) (h := e)),
    fun y p => List.le_apply_maxOn_of_mem ((mem A y).mpr p)⟩


structure Graph (V : Type) where
  E : V → V → Prop
  sym : ∀ {x y}, E x y → E y x
  irr : ∀ x, ¬ E x x

namespace Graph
variable (G : Graph V)
def indep (A : Set V) := ∀ ⦃x y⦄, A x → A y → ¬ G.E x y
def free (M : Set V) (x : V) := ∀ ⦃y⦄, M y → ¬ G.E x y
def mis (S M : Set V) := ∀ x, M x ↔ S x ∧ G.free M x
def N (S : Set V) (x : V) := cut S (G.E x)
def triangleFree := ∀ x, G.indep (G.E x)
def live (S : Set V) := ∀ ⦃x⦄, S x → ∃ y, G.N S x y
def m (S : Set V) := size (G.mis S)

variable {G} {S A M T : Set V}
omit [Small V] in
theorem mis.inside (h : G.mis S M) : sub M S := fun {x} p => ((h x).mp p).1
omit [Small V] in
theorem mis.ind (h : G.mis S M) : G.indep M :=
  fun {x _} p q => ((h x).mp p).2 q

theorem extend (a : sub A S) (i : G.indep A) :
    ∃ M, G.mis S M ∧ sub A M := by
  obtain ⟨M,⟨s,j,u⟩,maxi⟩ := maximum
    (A := fun M => sub M S ∧ G.indep M ∧ sub A M)
    ⟨A,a,i,fun _ p => p⟩ size
  refine ⟨M,fun x => ⟨fun p => ⟨s p,fun _ q => j p q⟩,?_⟩,u⟩
  rintro ⟨b,f⟩
  apply Classical.byContradiction
  intro n
  have z : G.indep (add x M) := by
    intro y w p q
    rcases p with rfl|p <;> rcases q with rfl|q
    · exact G.irr _
    · exact f q
    · exact fun e => f p (G.sym e)
    · exact j p q
  have l := maxi (add x M) ⟨by rintro y (rfl|p); exact b; exact s p,
    z,fun _ p => Or.inr (u p)⟩
  rw [plus n] at l
  omega

/-- Each avoidance row is realized by a maximal independent set. -/
theorem realize (a : sub A S) (i : G.indep A) (t : sub T S) (j : G.indep T) :
    ∃ M, G.mis S M ∧ ∀ x, A x → (M x ↔ G.free T x) := by
  let U := fun x => T x ∨ A x ∧ G.free T x
  have s : sub U S := by rintro x (p|p); exact t p; exact a p.1
  have k : G.indep U := by
    rintro x y (p|p) (q|q)
    · exact j p q
    · exact fun e => q.2 p (G.sym e)
    · exact p.2 q
    · exact i p.1 q.1
  obtain ⟨M,h,b⟩ := extend s k
  exact ⟨M,h,fun _ p => ⟨fun r _ q => h.ind r (b (Or.inl q)),
    fun f => b (Or.inr ⟨p,f⟩)⟩⟩

#print axioms realize
end Graph

theorem split (A B : Set V) : size A = size (cut A B) + size (diff A B) := by
  rw [← show (elts (cut A B) ++ elts (diff A B)).length =
      size (cut A B) + size (diff A B) from List.length_append]
  apply count
  · simp only [List.nodup_append,nd,mem,cut,diff]; grind
  · simp only [List.mem_append,mem,cut,diff]; grind

theorem zero : size (nilS : Set V) = 0 := count (l := []) (by simp) (by simp [nilS])
theorem one (x : V) : size (fun y => y = x) = 1 :=
  count (l := [x]) (by simp) (by simp)

theorem eqSub {A B : Set V} (s : sub A B) (h : size B ≤ size A) : A = B := by
  funext x
  exact propext ⟨@s x,fun b => byContradiction fun n => Nat.not_lt_of_ge h (strict s b n)⟩

theorem imageLe (A : Set V) (f : V → W) : size (img A f) ≤ size A := by
  have t : elts (img A f) ⊆ (elts A).map f := by intro x; simp [img]
  simpa [size] using len (nd _) t

theorem imageEq {A : Set V} {f : V → W}
    (i : ∀ ⦃x y⦄, A x → A y → f x = f y → x = y) : size (img A f) = size A := by
  have d : ((elts A).map f).Nodup := List.pairwise_map.mpr
    ((nd A).imp_of_mem (by
      intro x y a b n e
      exact n (i ((mem _ _).mp a) ((mem _ _).mp b) e)))
  simpa [size] using count (A := img A f) d (by simp [img])

theorem injLe {A : Set V} {B : Set W} (f : V → W)
    (s : ∀ ⦃x⦄, A x → B (f x))
    (i : ∀ ⦃x y⦄, A x → A y → f x = f y → x = y) : size A ≤ size B := by
  rw [← imageEq i]
  apply mono
  rintro _ ⟨x,a,rfl⟩
  exact s a

def del (x : V) (A : Set V) : Set V := fun y => A y ∧ y ≠ x
omit [Small V] in
theorem restore {A : Set V} {x} (a : A x) : add x (del x A) = A := by
  funext y; simp only [add,del]; grind
theorem smaller {A : Set V} {x} (a : A x) : size (del x A) < size A :=
  strict (fun _ p => p.1) a (fun p => p.2 rfl)

theorem setInd {p : Set V → Prop} (base : p nilS)
    (step : ∀ x A, ¬ A x → p A → p (add x A)) (A : Set V) : p A := by
  by_cases e : ∃ x, A x
  · obtain ⟨x,h⟩ := e
    have := smaller h
    exact restore h ▸ step x (del x A) (fun u => u.2 rfl) (setInd base step (del x A))
  · have : A = nilS := by funext x; simp [nilS]; grind
    rwa [this]
termination_by size A

def pow (A : Set V) : Set (Set V) := fun T => sub T A
theorem powSize (A : Set V) : size (pow A) = 2 ^ size A := by
  induction A using setInd with
  | base =>
    have e : pow (nilS : Set V) = (fun T => T = nilS) := by
      funext T
      apply propext
      exact ⟨fun h => funext fun x => propext ⟨@h x,False.elim⟩,
        by rintro rfl _ p; exact p⟩
    rw [e,one,zero,Nat.pow_zero]
  | step x A n ih =>
    rw [split _ (fun T => T x)]
    have a : cut (pow (add x A)) (fun T => T x) = img (pow A) (add x) := by
      funext T
      apply propext
      constructor
      · rintro ⟨s,t⟩
        exact ⟨del x T, fun _ p => (s p.1).resolve_left p.2,restore t⟩
      · rintro ⟨U,s,rfl⟩
        exact ⟨fun _ p => Or.imp_right (@s _) p,Or.inl rfl⟩
    have b : diff (pow (add x A)) (fun T => T x) = pow A := by
      funext T; simp only [diff,pow,sub,add]; grind
    have i : ∀ ⦃T U⦄, pow A T → pow A U → add x T = add x U → T = U := by
      intro T U t u e
      funext y
      have := congrFun e y
      unfold pow sub at t u
      simp only [add] at this
      grind
    rw [a,b,imageEq i,ih,plus n,Nat.pow_succ]; omega


def avoids (T U : Set V) := ∀ ⦃x⦄, T x → ¬ U x
def row (C : Set (Set V)) (T : Set V) := cut C (avoids T)
def parity (P R : Set (Set V)) := size (cut P R) % 2

/-- Inclusion-exclusion over F₂, retaining a disjointness test T. -/
theorem invert {C P Q : Set (Set V)} (U : Set V)
    (h : ∀ T, sub T U → parity P (row C T) = parity Q (row C T)) :
    parity P (cut C (sub U)) = parity Q (cut C (sub U)) := by
  let R := fun A T => cut (row C T) (sub A)
  suffices g : ∀ A T, sub A U → sub T U → parity P (R A T) = parity Q (R A T) by
    have e : R U nilS = cut C (sub U) := by
      funext x; simp [R,row,cut,avoids,nilS]
    rw [← e]; exact g U nilS (fun _ p => p) (fun _ p => p.elim)
  intro A
  induction A using setInd with
  | base =>
    intro T _ t
    have e : R nilS T = row C T := by funext x; simp [R,cut,sub,nilS]
    rw [e]; exact h T t
  | step x A _ ih =>
    intro T s t
    have a : sub A U := fun _ p => s (Or.inr p)
    have b : sub (add x T) U := by rintro _ (rfl|p); exact s (Or.inl rfl); exact t p
    have dec (D : Set (Set V)) : size (cut D (R A T)) =
        size (cut D (R (add x A) T)) + size (cut D (R A (add x T))) := by
      rw [split _ (fun N => N x)]
      congr 2 <;> funext N <;> simp only [R,cut,diff,row,sub,avoids,add] <;> grind
    have p := ih T a t
    have q := ih (add x T) a b
    unfold parity at *
    rw [dec,dec Q] at p
    omega

/-- Distinct nonzero rows suffice to separate every subset of columns. -/
theorem rank (C : Set (Set V)) (F : Set (Set (Set V)))
    (h : ∀ U, C U → ∀ T, sub T U → (∃ x, row C T x) → F (row C T)) :
    size C ≤ size F := by
  let sig := fun P => cut F (fun R => parity P R = 1)
  have i : ∀ ⦃P Q⦄, pow C P → pow C Q → sig P = sig Q → P = Q := by
    intro P Q p q e
    let D := fun U => C U ∧ ¬ (P U ↔ Q U)
    by_cases d : ∃ U, D U
    · obtain ⟨U,⟨c,n⟩,maxi⟩ := maximum d size
      have u : parity P (cut C (sub U)) = parity Q (cut C (sub U)) := by
        apply invert
        intro T t
        by_cases z : ∃ x, row C T x
        · have g := congrFun e (row C T)
          simp only [sig,cut,h U c T t z,true_and] at g
          unfold parity at *
          have := iff_of_eq g
          omega
        · have k : row C T = nilS := by funext x; simp [nilS]; grind
          rw [k]
          have v (A : Set (Set V)) : cut A nilS = nilS := by funext x; simp [cut,nilS]
          simp [parity,v]
      let L := cut C (sub U)
      have same : del U (cut P L) = del U (cut Q L) := by
        funext W
        by_cases b : L W ∧ W ≠ U
        · have r : P W ↔ Q W := by
            apply Classical.byContradiction; intro r
            exact b.2 (eqSub b.1.2 (maxi W ⟨b.1.1,r⟩)).symm
          simp [del,cut,r]
        · simp only [del,cut]; grind
      have l : L U := ⟨c,fun _ a => a⟩
      change size (cut P L) % 2 = size (cut Q L) % 2 at u
      rw [split _ (· = U),split (cut Q L) (· = U)] at u
      unfold del at same
      have k (A : Set (Set V)) :
          size (cut (cut A L) (· = U)) = if A U then 1 else 0 := by
        split
        · rw [← one U]; congr 1; funext W; simp only [cut]; grind
        · rw [← zero (V := Set V)]; congr 1; funext W; simp only [cut,nilS]; grind
      unfold diff at u; rw [k,k, same] at u
      split at u <;> split at u <;> first | contradiction | omega | grind
    · funext U
      exact propext (by
        by_cases c : C U
        · exact byContradiction fun n => d ⟨U,c,n⟩
        · exact ⟨fun a => (c (p a)).elim, fun a => (c (q a)).elim⟩)
  have b := injLe (A := pow C) (B := pow F) sig (fun _ _ _ a => a.1) i
  rw [powSize,powSize] at b
  exact Nat.le_of_not_gt fun n => Nat.not_lt_of_ge b (Nat.pow_lt_pow_right (by decide) n)

theorem surjLe {A : Set V} {B : Set W} (f : W → V)
    (s : ∀ ⦃x⦄, A x → ∃ y, B y ∧ f y = x) : size A ≤ size B :=
  Nat.le_trans (mono (B := img B f) s) (imageLe B f)

namespace Graph
variable {G : Graph V} {S A B M T : Set V}
def classes (G : Graph V) (S A : Set V) := img A (G.N S)
def hits (A M : Set V) := ∃ x, A x ∧ M x
def traces (G : Graph V) (S A : Set V) := img (G.mis S) (cut A)
def nonempty (M : Set V) := ∃ x, M x

/-- Uniform form, including an optional dummy empty column. -/
theorem traceCount (a : sub A S) (i : G.indep A)
    (j : ∀ x, A x → G.indep (G.N S x)) (extra : Prop) :
    size (fun U => G.classes S A U ∨ extra ∧ U = nilS) ≤
    size (fun R => G.traces S A R ∧ (nonempty R ∨ extra)) := by
  let C := fun U => G.classes S A U ∨ extra ∧ U = nilS
  let F := fun R => G.traces S A R ∧ (nonempty R ∨ extra)
  let f := fun R : Set V => fun U => G.classes S R U ∨ extra ∧ U = nilS
  suffices size C ≤ size (img F f) from Nat.le_trans this (imageLe F f)
  apply rank
  intro U c T t nz
  have b : sub U S ∧ G.indep U := by
    rcases c with ⟨x,p,rfl⟩|⟨_,rfl⟩
    · exact ⟨fun _ h => h.1,j x p⟩
    · exact ⟨fun _ p => p.elim,fun _ _ p => p.elim⟩
  have s : sub T S := fun _ p => b.1 (t p)
  obtain ⟨M,h,r⟩ := realize a i s (T := T) (fun _ _ p q => b.2 (t p) (t q))
  have g (x) (p : A x) : M x ↔ avoids T (G.N S x) :=
    (r x p).trans ⟨fun u _ y z => u y z.2,fun u _ y z => u y ⟨s y,z⟩⟩
  refine ⟨cut A M,⟨⟨M,h,rfl⟩,?_⟩,?_⟩
  · obtain ⟨_,(⟨x,p,rfl⟩|⟨e,_⟩),z⟩ := nz
    · exact Or.inl ⟨x,p,(g x p).mpr z⟩
    · exact Or.inr e
  · funext W
    apply propext
    constructor
    · rintro (⟨x,⟨p,q⟩,rfl⟩|⟨e,rfl⟩)
      · exact ⟨Or.inl ⟨x,p,rfl⟩,(g x p).mp q⟩
      · exact ⟨Or.inr ⟨e,rfl⟩,fun _ _ z => z.elim⟩
    · rintro ⟨(⟨x,p,rfl⟩|u),z⟩
      · exact Or.inl ⟨x,⟨p,(g x p).mpr z⟩,rfl⟩
      · exact Or.inr u

theorem traceLower (a : sub A S) (i : G.indep A)
    (j : ∀ x, A x → G.indep (G.N S x)) :
    size (G.classes S A) ≤ size (cut (G.traces S A) nonempty) := by
  unfold cut; simpa using traceCount a i j False

theorem tracePlus (a : sub A S) (i : G.indep A)
    (j : ∀ x, A x → G.indep (G.N S x)) (l : ∀ x, A x → nonempty (G.N S x)) :
    size (G.classes S A) + 1 ≤ size (G.traces S A) := by
  have n : ¬ G.classes S A nilS := by
    rintro ⟨x,p,e⟩
    obtain ⟨y,h⟩ := l x p
    rw [e] at h; exact h
  rw [← plus n]
  unfold add; simpa [or_comm] using traceCount a i j True

#print axioms traceLower
#print axioms tracePlus


variable {b : V}
def rest (G : Graph V) (P : Set V) (b : V) := diff P (G.E b)
def gain (G : Graph V) (P : Set V) (b : V) := diff (G.mis (G.rest P b)) (G.mis P)
def through (b : V) : Set (Set V) := fun M => M b

omit [Small V] in
theorem withVertex (n : ¬ S b) :
    cut (G.mis (add b S)) (through b) = img (G.mis (G.rest S b)) (add b) := by
  funext M
  apply propext
  constructor
  · rintro ⟨h,p⟩
    refine ⟨del b M,?_,restore p⟩
    intro x
    constructor
    · rintro ⟨m,e⟩
      exact ⟨⟨(h.inside m).resolve_left e,h.ind p m⟩,fun _ q => h.ind m q.1⟩
    · rintro ⟨⟨s,t⟩,f⟩
      refine ⟨(h x).mpr ⟨Or.inr s,?_⟩,by grind⟩
      intro y q
      by_cases e : y = b
      · subst y; exact fun r => t (G.sym r)
      · exact f ⟨q,e⟩
  · rintro ⟨M,h,rfl⟩
    refine ⟨fun x => ⟨?_,?_⟩,Or.inl rfl⟩
    · rintro (rfl|p)
      · refine ⟨Or.inl rfl,?_⟩
        rintro y (rfl|q)
        · exact G.irr _
        · exact (h.inside q).2
      · refine ⟨Or.inr (h.inside p).1,?_⟩
        rintro y (rfl|q)
        · exact fun e => (h.inside p).2 (G.sym e)
        · exact h.ind p q
    · rintro ⟨(rfl|s),f⟩
      · exact Or.inl rfl
      · exact Or.inr ((h x).mpr ⟨⟨s,fun r => f (Or.inl rfl) (G.sym r)⟩,
          fun _ q => f (Or.inr q)⟩)

theorem throughCount (G : Graph V) (n : ¬ S b) :
    size (cut (G.mis (add b S)) (through b)) = G.m (G.rest S b) := by
  rw [withVertex n]
  apply imageEq
  intro M T h j e
  have a : ¬ M b := fun p => n (h.inside p).1
  have c : ¬ T b := fun p => n (j.inside p).1
  funext x
  have := congrFun e x
  simp only [add] at this
  grind

omit [Small V] in
theorem withoutVertex (n : ¬ S b) :
    diff (G.mis (add b S)) (through b) = diff (G.mis S) (G.mis (G.rest S b)) := by
  funext M
  apply propext
  constructor
  · rintro ⟨h,k⟩
    refine ⟨fun x => ⟨fun p => ⟨(h.inside p).resolve_left (by
      rintro rfl; exact k p),fun _ q => h.ind p q⟩,
      fun p => (h x).mpr ⟨Or.inr p.1,p.2⟩⟩,?_⟩
    intro j
    exact k ((h b).mpr ⟨Or.inl rfl,fun _ q => (j.inside q).2⟩)
  · rintro ⟨h,k⟩
    refine ⟨fun x => ⟨fun p => ⟨Or.inr (h.inside p),fun _ q => h.ind p q⟩,?_⟩,
      fun p => n (h.inside p)⟩
    rintro ⟨(rfl|s),f⟩
    · exact (k (fun y => ⟨fun p => ⟨⟨h.inside p,f p⟩,fun _ q => h.ind p q⟩,
        fun r => (h y).mpr ⟨r.1.1,r.2⟩⟩)).elim
    · exact (h x).mpr ⟨s,f⟩

theorem insertion (G : Graph V) (n : ¬ S b) :
    G.m (add b S) = G.m S + size (G.gain S b) := by
  unfold m gain
  rw [split _ (through b),throughCount G n,withoutVertex n]
  have e : cut (G.mis S) (G.mis (G.rest S b)) = cut (G.mis (G.rest S b)) (G.mis S) :=
    funext fun _ => propext and_comm
  have p := split (G.mis S) (G.mis (G.rest S b))
  rw [e] at p
  unfold m
  have q := split (G.mis (G.rest S b)) (G.mis S)
  omega

end Graph

theorem unionSize (A B : Set V) :
    size (fun x => A x ∨ B x) + size (cut A B) = size A + size B := by
  have e : cut (fun x => A x ∨ B x) B = B := by funext x; simp [cut]; grind
  have f : diff (fun x => A x ∨ B x) B = diff A B := by funext x; simp [diff]; grind
  rw [split _ B,e,f]
  have := split A B
  omega

omit [Small V] in
theorem mapCount {A : Set V} {f g : V → W}
    (h : ∀ x y, A x → A y → f x = f y → g x = g y) :
    size (img A g) ≤ size (img A f) := by
  let pick := fun z => if p : img A f z then g (choose p) else z
  apply surjLe pick
  rintro _ ⟨x,a,rfl⟩
  have p : img A f (f x) := ⟨x,a,rfl⟩
  refine ⟨f x,p,?_⟩
  simp only [pick,dite_eq_left p]
  exact h _ _ (choose_spec p).1 a (choose_spec p).2

namespace Graph
variable {G : Graph V} {S A B M T : Set V} {b : V}
def missed (G : Graph V) (P C : Set V) (b : V) := fun y =>
  C y ∧ ¬ G.E b y ∧ ∃ x, C x ∧ G.E b x ∧ G.N P x = G.N P y

omit [Small V] in
theorem same {x y : V} (h : G.N S x = G.N S y) {z} (s : S z) :
    G.E x z ↔ G.E y z := by
  have := congrFun h z
  simpa [N,cut,s] using this

theorem splitClasses (G : Graph V) (A : Set V) (_n : ¬ S b) :
    size (G.classes (add b S) A) =
      size (G.classes S A) + size (G.classes S (G.missed S A b)) := by
  let H := cut A (G.E b)
  let L := diff A (G.E b)
  let K := G.classes S H
  let J := G.classes S L
  have u : (fun x => K x ∨ J x) = G.classes S A := by
    funext x; simp only [K,J,H,L,classes,img,cut,diff]; grind
  have v : cut K J = G.classes S (G.missed S A b) := by
    funext x; simp only [K,J,H,L,classes,img,cut,diff,missed]; grind
  have t (D : Set V) (p : ∀ x y, D x → D y → (G.E b x ↔ G.E b y)) :
      size (G.classes (add b S) D) = size (G.classes S D) := by
    apply Nat.le_antisymm
    · apply mapCount
      intro x y a c e
      funext z
      apply propext
      by_cases r : z = b
      · subst z
        exact and_congr_right fun _ => ⟨fun g => G.sym ((p x y a c).mp (G.sym g)),
          fun g => G.sym ((p x y a c).mpr (G.sym g))⟩
      · simp only [N,cut,add,r,false_or]
        exact and_congr_right (fun s => same e s)
    · apply mapCount
      intro x y _ _ e
      funext z
      exact propext (and_congr_right fun s => same e (Or.inr s))
  have a : cut (G.classes (add b S) A) (through b) = G.classes (add b S) H := by
    funext W; apply propext
    constructor
    · rintro ⟨⟨x,p,rfl⟩,q⟩; exact ⟨x,⟨p,G.sym q.2⟩,rfl⟩
    · rintro ⟨x,⟨p,q⟩,rfl⟩; exact ⟨⟨x,p,rfl⟩,Or.inl rfl,G.sym q⟩
  have c : diff (G.classes (add b S) A) (through b) = G.classes (add b S) L := by
    funext W; apply propext
    constructor
    · rintro ⟨⟨x,p,rfl⟩,q⟩; exact ⟨x,⟨p,fun e => q ⟨Or.inl rfl,G.sym e⟩⟩,rfl⟩
    · rintro ⟨x,⟨p,q⟩,rfl⟩; exact ⟨⟨x,p,rfl⟩,fun e => q (G.sym e.2)⟩
  rw [split _ (through b),a,c,t H (fun _ _ x y => iff_of_true x.2 y.2),
    t L (fun _ _ x y => iff_of_false x.2 y.2),← u,← v]
  exact (unionSize K J).symm


theorem hitBound (a : sub A S) (i : G.indep A) (tri : G.triangleFree) :
    size (G.classes S A) ≤ size (cut (G.mis S) (hits A)) := by
  apply Nat.le_trans (traceLower a i (fun x _ _ _ p q => tri x p.2 q.2))
  apply surjLe (cut A)
  rintro _ ⟨⟨M,h,rfl⟩,z⟩
  exact ⟨M,⟨h,z⟩,rfl⟩

/-- All missed vertices may be used, with distinct columns counted just once. -/
theorem gainBound (tri : G.triangleFree) (c : sub A S) (b : V) :
    let Y := G.missed S A b
    let r := size (G.classes S Y)
    let K := G.gain S b
    r ≤ size K ∧
    (G.live A → (∀ M, G.mis (G.rest S b) M → ¬ G.mis S M) → r + 1 ≤ size K) ∧
    (∀ M, K M → ¬ hits Y M → r + 1 ≤ size K) := by
  let Y := G.missed S A b
  let R := G.rest S b
  have a : sub Y R := fun _ p => ⟨c p.1,p.2.1⟩
  have keep (y) (p : Y y) : G.N R y = G.N S y := by
    obtain ⟨x,_,e,h⟩ := p.2.2
    funext z
    exact propext ⟨fun q => ⟨q.1.1,q.2⟩,fun q =>
      ⟨⟨q.1,fun t => tri b e t ((same h q.1).mpr q.2)⟩,q.2⟩⟩
  have k : G.classes R Y = G.classes S Y := by
    funext U
    apply propext
    constructor
    · rintro ⟨y,p,rfl⟩; exact ⟨y,p,(keep y p).symm⟩
    · rintro ⟨y,p,rfl⟩; exact ⟨y,p,keep y p⟩
  have i : G.indep Y := by
    intro y z p q e
    obtain ⟨u,w,d,h⟩ := p.2.2
    obtain ⟨v,_,f,g⟩ := q.2.2
    exact tri b f d ((same g (c w)).mpr (G.sym ((same h (c q.1)).mpr e)))
  have inc : sub (cut (G.mis R) (hits Y)) (G.gain S b) := by
    rintro M ⟨m,y,p,t⟩
    obtain ⟨x,w,e,h⟩ := p.2.2
    refine ⟨m,fun j => ?_⟩
    have u := (j x).mpr ⟨c w,fun _ q r => j.ind t q ((same h (j.inside q)).mp r)⟩
    exact (m.inside u).2 e
  have z := hitBound a i tri
  rw [k] at z
  refine ⟨Nat.le_trans z (mono inc),?_,?_⟩
  · intro l all
    have pos (y) (p : Y y) : nonempty (G.N R y) := by
      rw [keep y p]
      obtain ⟨u,d,e⟩ := l p.1
      exact ⟨u,c d,e⟩
    have t := tracePlus a i (fun x _ _ _ p q => tri x p.2 q.2) pos
    rw [k] at t
    exact Nat.le_trans t (Nat.le_trans (imageLe _ _) (mono (fun M m => ⟨m,all M m⟩)))
  · intro M m n
    exact Nat.lt_of_le_of_lt z (strict inc m (fun u => n u.2))

#print axioms insertion
#print axioms splitClasses
#print axioms gainBound


def active (G : Graph V) (S : Set V) := fun x => S x ∧ nonempty (G.N S x)
/-- Number of distinct nonempty open neighbourhoods in the induced graph. -/
def width (G : Graph V) (S : Set V) := size (G.classes S (G.active S))
def degree (G : Graph V) (S : Set V) (x : V) := size (G.N S x)
def pivot (G : Graph V) (S : Set V) (v : V) :=
  G.active S v ∧ ∀ x, G.active S x → G.degree S v ≤ G.degree S x

variable {v : V}
omit [Small V] in
theorem activeLive (G : Graph V) (S : Set V) : G.live (G.active S) := by
  rintro x ⟨s,y,t,e⟩
  exact ⟨y,⟨t,x,s,G.sym e⟩,e⟩

theorem choosePivot (e : nonempty (G.active S)) : ∃ v, G.pivot S v := by
  obtain ⟨v,p,h⟩ := maximum (A := G.active S) e (fun x => size S - G.degree S x)
  refine ⟨v,p,fun x a => ?_⟩
  have t : G.degree S v ≤ size S := mono (fun _ q => q.1)
  have := h x a
  omega

theorem pivot.classify (p : G.pivot S v) {x} (a : G.active S x) :
    G.N S x = G.N S v ∨ G.N S v x ∨ G.active (G.rest S v) x := by
  by_cases b : G.E v x
  · exact Or.inr (Or.inl ⟨a.1,b⟩)
  by_cases c : nonempty (G.N (G.rest S v) x)
  · exact Or.inr (Or.inr ⟨⟨a.1,b⟩,c⟩)
  exact Or.inl (eqSub (fun y q => ⟨q.1,byContradiction fun n => c ⟨y,⟨q.1,n⟩,q.2⟩⟩)
    (p.2 x a))

theorem pivot.parts (p : G.pivot S v) :
    G.width S ≤ size (G.classes S (G.active (G.rest S v))) +
      size (G.classes S (G.N S v)) + 1 := by
  let C := G.classes S (G.active (G.rest S v))
  let B := G.classes S (G.N S v)
  have t : sub (G.classes S (G.active S)) (fun U => (C U ∨ B U) ∨ U = G.N S v) := by
    rintro _ ⟨x,a,rfl⟩
    rcases p.classify a with e|e|e
    · exact Or.inr e
    · exact Or.inl (Or.inr ⟨x,e,rfl⟩)
    · exact Or.inl (Or.inl ⟨x,e,rfl⟩)
  have i := unionSize C B
  have j := unionSize (fun U => C U ∨ B U) (· = G.N S v)
  rw [one] at j
  apply Nat.le_trans (mono t)
  change _ ≤ size C + size B + 1
  omega

theorem pivot.firstCount (p : G.pivot S v) (tri : G.triangleFree) :
    G.m (G.rest S v) + size (G.classes S (G.N S v)) ≤ G.m S ∧
    (G.m (G.rest S v) + size (G.classes S (G.N S v)) = G.m S →
      ∀ M T, G.mis S M → G.mis S T → sub (G.N S v) M → sub (G.N S v) T → M = T) := by
  let B := G.N S v
  let F := diff (G.mis S) (through v)
  let L := cut (G.traces S B) nonempty
  have i : G.indep B := fun _ _ x y => tri v x.2 y.2
  have t : size (G.classes S B) ≤ size L :=
    traceLower (fun _ q => q.1) i (fun x _ _ _ a b => tri x a.2 b.2)
  have a : size (cut (G.mis S) (through v)) = G.m (G.rest S v) := by
    have e := throughCount G (S := del v S) (b := v) (fun u => u.2 rfl)
    rw [restore p.1.1] at e
    -- The pivot itself is isolated in rest S v. Include it by extension.
    have r : G.rest (del v S) v = del v (G.rest S v) := by
      funext x; simp [rest,diff,del]; grind
    rw [r] at e
    have k : cut (G.mis (G.rest S v)) (through v) = G.mis (G.rest S v) := by
      funext M; apply propext
      exact ⟨fun q => q.1,fun h => ⟨h,(h v).mpr ⟨⟨p.1.1,G.irr v⟩,
        fun _ q => (h.inside q).2⟩⟩⟩
    have z := throughCount G (S := del v (G.rest S v)) (b := v) (fun u => u.2 rfl)
    have w : G.rest (del v (G.rest S v)) v = del v (G.rest S v) := by
      funext x; simp [rest,diff,del]; grind
    rw [restore (show G.rest S v v from ⟨p.1.1,G.irr v⟩),k,w] at z
    exact e.trans z.symm
  have dec : G.m S = G.m (G.rest S v) + size F := (split _ _).trans (by rw [a])
  have cover : sub L (img F (cut B)) := by
    rintro _ ⟨⟨M,h,rfl⟩,x,q,u⟩
    exact ⟨M,⟨h,fun y => h.ind y u q.2⟩,rfl⟩
  have d := Nat.le_trans t (Nat.le_trans (mono cover) (imageLe _ _))
  refine ⟨by rw [dec]; exact Nat.add_le_add_left d _,?_⟩
  intro eq M T h j m u
  apply byContradiction
  intro n
  have c : sub L (img (del M F) (cut B)) := by
    intro W l
    obtain ⟨Z,g,rfl⟩ := cover l
    by_cases e : Z = M
    · subst Z
      obtain ⟨x,b⟩ := p.1.2
      refine ⟨T,⟨⟨j,fun y => j.ind y (u b) b.2⟩,Ne.symm n⟩,?_⟩
      funext y
      exact propext ⟨fun q => ⟨q.1,m q.1⟩,fun q => ⟨q.1,u q.1⟩⟩
    · exact ⟨Z,⟨g,e⟩,rfl⟩
  obtain ⟨x,b⟩ := p.1.2
  have s := smaller (A := F) (x := M) ⟨h,fun y => h.ind y (m b) b.2⟩
  have z := Nat.le_trans t (Nat.le_trans (mono c) (imageLe _ _))
  change G.m _ + size (G.classes S B) = _ at eq
  omega


/-- Monotonicity of m(P) minus the number of C-classes, in any interval. -/
theorem telescope {S : Set V} (tri : G.triangleFree) (c : sub A T) (s : sub T S) :
    G.m T + size (G.classes S A) ≤ G.m S + size (G.classes T A) := by
  by_cases e : ∃ b, S b ∧ ¬ T b
  · obtain ⟨b,h,n⟩ := e
    have r := smaller h
    have u : sub T (del b S) := fun _ q => ⟨s q,by rintro rfl; exact n q⟩
    have a := telescope tri c u
    have z : ¬ del b S b := fun p => p.2 rfl
    have k := insertion G z
    have j := splitClasses G A z
    rw [restore h] at k j
    have g := (gainBound tri (S := del b S) (fun _ q => u (c q)) b).1
    omega
  · have f : S = T := by funext x; exact propext ⟨fun p => byContradiction fun n => e ⟨x,p,n⟩,@s x⟩
    rw [f]; exact Nat.le_refl _
termination_by size S

theorem pivot.firstStep (p : G.pivot S v) (tri : G.triangleFree)
    (h : G.N S v b) :
    let P := G.rest S v
    let C := G.active P
    G.m P + size (G.classes (add b P) C) + 1 ≤ G.m (add b P) + G.width P := by
  let P := G.rest S v
  let C := G.active P
  have n : ¬ P b := fun q => q.2 h.2
  have g := (gainBound tri (A := C) (S := P) (fun _ q => q.1) b).2.1 (activeLive G P)
  have u : ∀ M, G.mis (G.rest P b) M → ¬ G.mis P M := by
    intro M j k
    have t := (k v).mpr ⟨⟨p.1.1,G.irr v⟩,fun _ q => (k.inside q).2⟩
    exact (j.inside t).2 (G.sym h.2)
  have := g u
  change G.m P + size (G.classes (add b P) C) + 1 ≤ G.m (add b P) + size (G.classes P C)
  rw [splitClasses G C n,insertion G n]
  omega

theorem pivot.secondCount (p : G.pivot S v) (tri : G.triangleFree) :
    let P := G.rest S v
    let C := G.active P
    G.m P + size (G.classes S C) + 1 ≤ G.m S + G.width P := by
  obtain ⟨b,h⟩ := p.1.2
  have k := p.firstStep tri h
  have s : sub (add b (G.rest S v)) S := by rintro x (rfl|q); exact h.1; exact q.1
  have t := telescope (T := add b (G.rest S v)) tri (A := G.active (G.rest S v)) (fun _ q => Or.inr q.1) s
  omega

theorem pivot.noExtra (p : G.pivot S v) (tri : G.triangleFree)
    (eq : G.m (G.rest S v) + size (G.classes S (G.active (G.rest S v))) + 1 =
      G.m S + G.width (G.rest S v))
    {w} (a : G.N S v w) (h : G.N S v b) (ne : b ≠ w) :
    let P := add w (G.rest S v)
    ∀ M, G.gain P b M → hits (G.missed P (G.active (G.rest S v)) b) M := by
  let R := G.rest S v
  let C := G.active R
  let P := add w R
  have n : ¬ P b := by rintro (e|q); exact ne e; exact q.2 h.2
  have c : sub C P := fun _ q => Or.inr q.1
  have s : sub (add b P) S := by
    rintro x (rfl|rfl|q); exact h.1; exact a.1; exact q.1
  intro _ M m
  apply byContradiction
  intro z
  have g := (gainBound tri c b).2.2 M m z
  have t := telescope (T := add b P) tri (A := G.active R) (fun _ q => Or.inr (c q)) s
  have k := p.firstStep tri a
  rw [insertion G n,splitClasses G (G.active R) n] at t
  unfold C P R at g
  unfold P R at t
  omega

theorem doubleCount (p : G.pivot S v) (tri : G.triangleFree)
    (ih : G.width (G.rest S v) + 2 ≤ 2 * G.m (G.rest S v)) :
    G.width S + 2 ≤ 2 * G.m S ∧
    (G.width S + 2 = 2 * G.m S →
      G.width (G.rest S v) + 2 = 2 * G.m (G.rest S v) ∧
      G.m (G.rest S v) + size (G.classes S (G.N S v)) = G.m S ∧
      G.m (G.rest S v) + size (G.classes S (G.active (G.rest S v))) + 1 =
        G.m S + G.width (G.rest S v)) := by
  have a := p.parts
  have b := (p.firstCount tri).1
  have c := p.secondCount tri
  omega

theorem baseBound (G : Graph V) (S : Set V) (z : ¬ nonempty (G.active S)) :
    G.width S + 2 ≤ 2 * G.m S := by
  have e : G.classes S (G.active S) = nilS := by
    funext U
    exact propext ⟨by rintro ⟨x,p,_⟩; exact z ⟨x,p⟩,False.elim⟩
  obtain ⟨M,h,_⟩ := extend (G := G) (A := nilS) (S := S)
    (fun _ q => q.elim) (fun _ _ q => q.elim)
  have i : size (fun T => T = M) ≤ G.m S := mono (by rintro _ rfl; exact h)
  rw [one] at i
  unfold width
  rw [e,zero]; omega

theorem pivot.smallerRest (p : G.pivot S v) : size (G.rest S v) < size S := by
  obtain ⟨b,h⟩ := p.1.2
  exact strict (fun _ q => q.1) h.1 (fun q => q.2 h.2)

theorem lower (tri : G.triangleFree) (S : Set V) : G.width S + 2 ≤ 2 * G.m S := by
  by_cases e : nonempty (G.active S)
  · obtain ⟨v,p⟩ := choosePivot e
    have := p.smallerRest
    exact (doubleCount p tri (lower tri (G.rest S v))).1
  · exact baseBound G S e
termination_by size S

def separated (G : Graph V) (S : Set V) :=
  ∀ ⦃x y⦄, S x → S y → G.N S x = G.N S y → x = y

theorem fullWidth (l : G.live S) (t : G.separated S) : G.width S = size S := by
  have e : G.active S = S := funext fun _ => propext ⟨And.left,fun s => ⟨s,l s⟩⟩
  unfold width classes
  rw [e,imageEq t]

theorem conjecture15 (tri : G.triangleFree) (l : G.live S) (t : G.separated S) :
    (size S + 1) / 2 + 1 ≤ G.m S := by
  have h := lower tri S
  rw [fullWidth l t] at h
  omega

#print axioms doubleCount
#print axioms conjecture15


/-- Shores cover all nonisolated vertices. -/
structure Shores (G : Graph V) (S X Y : Set V) : Prop where
  left : sub X (G.active S)
  right : sub Y (G.active S)
  indL : G.indep X
  indR : G.indep Y
  cover : ∀ ⦃x⦄, G.active S x → X x ∨ Y x

variable {X Y : Set V}
omit [Small V] in
theorem Shores.swap (s : G.Shores S X Y) : G.Shores S Y X :=
  ⟨s.right,s.left,s.indR,s.indL,fun _ p => (s.cover p).symm⟩

omit [Small V] in
theorem Shores.across (s : G.Shores S X Y) {x y} (p : X x) (q : S y)
    (e : G.E x y) : Y y :=
  (s.cover ⟨q,x,(s.left p).1,G.sym e⟩).resolve_left (fun t => s.indL p t e)

omit [Small V] in
theorem Shores.neighbor (s : G.Shores S X Y) {x} (p : X x) :
    ∃ y, Y y ∧ G.E x y := by
  obtain ⟨y,q,e⟩ := (s.left p).2
  exact ⟨y,s.across p q e,e⟩

/-- Encode a maximal set by the vertices of Y it omits. -/
theorem Shores.codes (s : G.Shores S X Y) :
    sub (add nilS (G.classes S X)) (img (G.mis S) (diff Y)) ∧
    img (G.mis S) (diff Y) Y := by
  have a : sub Y S := fun _ q => (s.right q).1
  constructor
  · rintro _ (rfl|⟨x,p,rfl⟩)
    · obtain ⟨M,h,u⟩ := extend a s.indR
      exact ⟨M,h,funext fun _ => propext ⟨fun q => q.2 (u q.1),False.elim⟩⟩
    · obtain ⟨M,h,u⟩ := realize a s.indR (T := fun z => z = x)
        (by rintro _ rfl; exact (s.left p).1) (by rintro _ _ rfl rfl; exact G.irr _)
      refine ⟨M,h,?_⟩
      funext y
      apply propext
      constructor
      · rintro ⟨q,n⟩
        refine ⟨a q,byContradiction fun z => n ((u y q).mpr ?_)⟩
        rintro _ rfl e; exact z (G.sym e)
      · rintro ⟨q,e⟩
        have b := s.across p q e
        exact ⟨b,fun m => (u y b).mp m rfl (G.sym e)⟩
  · obtain ⟨M,h,u⟩ := extend (S := S) (fun _ q => (s.left q).1) s.indL
    refine ⟨M,h,?_⟩
    funext y
    apply propext
    refine ⟨And.left,fun q => ⟨q,?_⟩⟩
    obtain ⟨x,p,e⟩ := s.swap.neighbor q
    exact fun m => h.ind m (u p) e

theorem Shores.count (s : G.Shores S X Y) :
    size (G.classes S X) + 1 ≤ G.m S ∧
    (size (G.classes S X) + 1 = G.m S → nonempty Y → ∃ x, X x ∧ G.N S x = Y) := by
  have n : ¬ G.classes S X nilS := by
    rintro ⟨x,p,e⟩
    obtain ⟨y,q⟩ := (s.left p).2
    rw [e] at q; exact q
  have i : size (img (G.mis S) (diff Y)) ≤ G.m S := imageLe _ _
  rw [← plus n]
  refine ⟨Nat.le_trans (mono s.codes.1) i,fun e y => ?_⟩
  have r := eqSub s.codes.1 (Nat.le_trans i (Nat.le_of_eq e.symm))
  have k := s.codes.2
  rw [← r] at k
  rcases k with h|h
  · obtain ⟨z,p⟩ := y; rw [h] at p; exact p.elim
  · exact h

theorem Shores.universal (s : G.Shores S X Y) (e : G.width S + 2 = 2 * G.m S)
    (z : nonempty (G.active S)) : ∃ x, X x ∧ G.N S x = Y := by
  have t : sub (G.classes S (G.active S)) (fun U => G.classes S X U ∨ G.classes S Y U) := by
    rintro _ ⟨x,p,rfl⟩
    rcases s.cover p with a|a
    · exact Or.inl ⟨x,a,rfl⟩
    · exact Or.inr ⟨x,a,rfl⟩
  apply s.count.2
  · have := unionSize (G.classes S X) (G.classes S Y)
    have a := mono t
    have b := s.swap.count.1
    have c := s.count.1
    unfold width at e
    omega
  · obtain ⟨x,p⟩ := z
    rcases s.cover p with a|a
    · obtain ⟨y,q,_⟩ := s.neighbor a
      exact ⟨y,q⟩
    · exact ⟨x,a⟩

theorem pivot.sees (p : G.pivot S v) (tri : G.triangleFree)
    (eq : G.m (G.rest S v) + size (G.classes S (G.N S v)) = G.m S)
    {x y} (a : S x) (c : S y) (e : G.E x y) :
    (∃ b, G.N S v b ∧ G.E b x) ∨ (∃ b, G.N S v b ∧ G.E b y) := by
  have aux (z) (u : S z) (n : ¬ ∃ b, G.N S v b ∧ G.E b z) :
      ∃ M, G.mis S M ∧ sub (G.N S v) M ∧ M z := by
    have i : G.indep (add z (G.N S v)) := by
      rintro r t (rfl|d) (rfl|f)
      · exact G.irr _
      · exact fun g => n ⟨t,f,G.sym g⟩
      · exact fun g => n ⟨r,d,g⟩
      · exact tri v d.2 f.2
    obtain ⟨M,h,k⟩ := extend (S := S) (by rintro _ (rfl|q); exact u; exact q.1) i
    exact ⟨M,h,fun _ q => k (Or.inr q),k (Or.inl rfl)⟩
  apply or_iff_not_imp_left.mpr
  intro n
  apply byContradiction
  intro f
  obtain ⟨M,h,m,r⟩ := aux x a n
  obtain ⟨T,j,t,s⟩ := aux y c f
  have := (p.firstCount tri).2 eq M T h j m t
  subst T; exact h.ind r s e

#print axioms Shores.universal


/-- If b misses Y, every member of B must miss Y at tightness. -/
theorem pivot.allMiss (p : G.pivot S v) (tri : G.triangleFree)
    (eq : G.m (G.rest S v) + size (G.classes S (G.active (G.rest S v))) + 1 =
      G.m S + G.width (G.rest S v))
    (s : G.Shores (G.rest S v) X Y)
    (h : G.N S v b) (f : G.free Y b) :
    ∀ ⦃w⦄, G.N S v w → G.free Y w := by
  intro w a y t e
  have n : b ≠ w := by rintro rfl; exact f t e
  let R := G.rest S v
  let P := add w R
  have u : sub Y (G.rest P b) := fun _ q => ⟨Or.inr (s.right q).1,f q⟩
  obtain ⟨M,j,k⟩ := extend u s.indR
  have g : G.gain P b M := by
    refine ⟨j,fun old => ?_⟩
    have d : G.free M v := by
      intro z m
      rcases old.inside m with rfl|r
      · exact (j.ind m (k t) e).elim
      · exact r.2
    have mv := (old v).mpr ⟨Or.inr ⟨p.1.1,G.irr v⟩,d⟩
    exact (j.inside mv).2 (G.sym h.2)
  obtain ⟨z,⟨_,_,x,c,r,tw⟩,m⟩ := p.noExtra tri eq a h n M g
  have i : X x := (s.cover c).resolve_right (fun q => f q r)
  obtain ⟨y',q,d⟩ := s.neighbor i
  have o : P y' := Or.inr (s.right q).1
  exact j.ind m (k q) ((same tw o).mp d)

def bipartite (G : Graph V) (S : Set V) :=
  ∃ L, sub L S ∧ G.indep L ∧ G.indep (diff S L)

omit [Small V] in
theorem sides (i : sub X S) (j : G.indep X) (k : G.indep Y)
    (u : ∀ ⦃z⦄, G.active S z → X z ∨ Y z) : G.bipartite S := by
  refine ⟨X,i,j,?_⟩
  intro x y a b e
  exact k ((u ⟨a.1,y,b.1,e⟩).resolve_left a.2)
    ((u ⟨b.1,x,a.1,G.sym e⟩).resolve_left b.2) e

omit [Small V] in
theorem shoresOf (s : G.bipartite S) : ∃ X Y, G.Shores S X Y := by
  obtain ⟨L,_,i,j⟩ := s
  refine ⟨cut (G.active S) L,diff (G.active S) L,fun _ p => p.1,fun _ p => p.1,
    fun _ _ p q => i p.2 q.2,fun _ _ p q => j ⟨p.1.1,p.2⟩ ⟨q.1.1,q.2⟩,?_⟩
  intro x p
  by_cases a : L x
  · exact Or.inl ⟨p,a⟩
  · exact Or.inr ⟨p,a⟩

omit [Small V] in
theorem liftSides (tri : G.triangleFree) (s : G.Shores (G.rest S v) X Y)
    (f : ∀ ⦃w⦄, G.N S v w → G.free Y w) : G.bipartite S := by
  let L := fun x => G.N S v x ∨ Y x
  have i : sub L S := by rintro _ (p|p); exact p.1; exact (s.right p).1.1
  have j : G.indep L := by
    rintro x y (p|p) (q|q)
    · exact tri v p.2 q.2
    · exact f p q
    · exact fun e => f q p (G.sym e)
    · exact s.indR p q
  refine ⟨L,i,j,?_⟩
  intro x y a b e
  have r : G.rest S v x := ⟨a.1,fun g => a.2 (Or.inl ⟨a.1,g⟩)⟩
  have t : G.rest S v y := ⟨b.1,fun g => b.2 (Or.inl ⟨b.1,g⟩)⟩
  exact s.indL ((s.cover ⟨r,y,t,e⟩).resolve_right (fun q => a.2 (Or.inr q)))
    ((s.cover ⟨t,x,r,G.sym e⟩).resolve_right (fun q => b.2 (Or.inr q))) e

theorem equality (tri : G.triangleFree) (S : Set V) (eq : G.width S + 2 = 2 * G.m S) :
    G.bipartite S := by
  by_cases z : nonempty (G.active S)
  · obtain ⟨v,p⟩ := choosePivot z
    obtain ⟨tight,a,c⟩ := (doubleCount p tri (lower tri _)).2 eq
    have := p.smallerRest
    obtain ⟨X,Y,s⟩ := shoresOf (equality tri (G.rest S v) tight)
    by_cases q : nonempty (G.active (G.rest S v))
    · obtain ⟨x,u,h⟩ := s.universal tight q
      obtain ⟨y,w,j⟩ := s.swap.universal tight q
      have e : G.N (G.rest S v) x y := by rw [h]; exact w
      rcases p.sees tri a (s.left u).1.1 (s.right w).1.1 e.2 with ⟨b,m,r⟩|⟨b,m,r⟩
      · apply liftSides tri s
        apply p.allMiss tri c s m
        intro t d g
        rw [← h] at d
        exact tri b r g d.2
      · apply liftSides tri s.swap
        apply p.allMiss tri c s.swap m
        intro t d g
        rw [← j] at d
        exact tri b r g d.2
    · exact liftSides tri s (fun _ _ y t => (q ⟨y,s.right t⟩).elim)
  · exact sides (X := nilS) (Y := nilS) (fun _ p => p.elim)
      (fun _ _ p => p.elim) (fun _ _ p => p.elim) (fun x p => (z ⟨x,p⟩).elim)
termination_by size S

theorem evenEquality (tri : G.triangleFree) (l : G.live S) (t : G.separated S)
    (even : size S % 2 = 0) (eq : G.m S = (size S + 1) / 2 + 1) : G.bipartite S := by
  apply equality tri
  rw [fullWidth l t]; omega

#print axioms pivot.allMiss
#print axioms evenEquality


omit [Small V] in
/-- The fixed-point definition is exactly inclusion maximality inside S. -/
theorem maximal_iff : G.mis S M ↔ sub M S ∧ G.indep M ∧
    ∀ T, sub M T → sub T S → G.indep T → T = M := by
  constructor
  · intro h
    refine ⟨h.inside,h.ind,fun T u t i => ?_⟩
    funext x
    exact propext ⟨fun p => (h x).mpr ⟨t p,fun _ q => i p (u q)⟩,@u x⟩
  · rintro ⟨a,i,k⟩ x
    refine ⟨fun p => ⟨a p,fun _ q => i p q⟩,?_⟩
    rintro ⟨s,f⟩
    have e : add x M = M := by
      apply k _ (fun _ q => Or.inr q) (by rintro _ (rfl|p); exact s; exact a p)
      rintro y z (rfl|p) (rfl|q)
      · exact G.irr _
      · exact f q
      · exact fun g => f p (G.sym g)
      · exact i p q
    exact (iff_of_eq (congrFun e x)).mp (Or.inl rfl)

/-- Paper Lemma 1. Only the neighbourhoods tested must be independent. -/
theorem lemma1 (a : sub A S) (i : G.indep A)
    (j : ∀ x, A x → G.indep (G.N S x))
    (d : ∀ ⦃x y⦄, A x → A y → G.N S x = G.N S y → x = y) :
    size A ≤ size (cut (G.traces S A) nonempty) ∧
    ((∀ x, A x → nonempty (G.N S x)) → size A + 1 ≤ size (G.traces S A)) := by
  rw [← imageEq d]
  exact ⟨traceLower a i j,tracePlus a i j⟩

theorem allowingIsolates (tri : G.triangleFree) (t : G.separated S) :
    size S / 2 + 1 ≤ G.m S := by
  have u : sub (G.classes S S) (fun U => G.classes S (G.active S) U ∨ U = nilS) := by
    rintro _ ⟨x,h,rfl⟩
    by_cases q : nonempty (G.N S x)
    · exact Or.inl ⟨x,⟨h,q⟩,rfl⟩
    · exact Or.inr (funext fun y => propext ⟨fun p => q ⟨y,p⟩,False.elim⟩)
  have a := mono u
  have e : size (G.classes S S) = size S := imageEq t
  have w := unionSize (G.classes S (G.active S)) (· = nilS)
  rw [one] at w
  have l := lower tri S
  unfold width at l
  omega

end Graph

instance {n : Nat} : Small (Fin n) where
  cover := ⟨List.finRange n,List.mem_finRange⟩

namespace Graph

/-- Paper Theorem 2 on every labelled finite graph, including order zero. -/
theorem theorem2 {n : Nat} (G : Graph (Fin n))
    (tri : G.triangleFree)
    (distinct : ∀ x y, G.E x = G.E y → x = y)
    (positive : ∀ x, ∃ y, G.E x y) :
    let mG := G.m (fun _ => True)
    (n + 1) / 2 + 1 ≤ mG ∧
    (n % 2 = 0 → mG = (n + 1) / 2 + 1 → G.bipartite (fun _ => True)) := by
  let S : Set (Fin n) := fun _ => True
  have s : size S = n :=
    (count (List.nodup_finRange n) (fun x => iff_of_true (List.mem_finRange x) trivial)).trans
      List.length_finRange
  have l : G.live S := by
    intro x _
    obtain ⟨y,e⟩ := positive x
    exact ⟨y,trivial,e⟩
  have t : G.separated S := fun x y _ _ h =>
    distinct x y (funext fun _ => propext (same h trivial))
  have a := conjecture15 tri l t
  have b := evenEquality tri l t
  rw [s] at a b
  exact ⟨a,b⟩

#print axioms maximal_iff
#print axioms lemma1
#print axioms allowingIsolates
#print axioms theorem2

/-- A nonempty equality instance, including an exact count of the maximal sets. -/
theorem edgeExample : ∃ G : Graph (Fin 2), G.triangleFree ∧
    (∀ x y, G.E x = G.E y → x = y) ∧ (∀ x, ∃ y, G.E x y) ∧
    G.m (fun _ => True) = 2 ∧ G.bipartite (fun _ => True) := by
  let G : Graph (Fin 2) := ⟨(· ≠ ·),fun e => Ne.symm e,fun _ e => e rfl⟩
  have i : G.triangleFree := by
    change ∀ x y z : Fin 2, x ≠ y → x ≠ z → ¬ y ≠ z
    omega
  have t : ∀ x y, G.E x = G.E y → x = y := by
    intro x y h
    exact byContradiction fun n => G.irr y ((iff_of_eq (congrFun h y)).mp n)
  have l : ∀ x, ∃ y, G.E x y := by
    intro x
    by_cases h : x = 0
    · subst x; exact ⟨1,by change (0 : Fin 2) ≠ 1; decide⟩
    · exact ⟨0,h⟩
  have k := theorem2 G i t l
  let S : Set (Fin 2) := fun _ => True
  have u : G.m S ≤ size S := by
    apply surjLe (fun x y => y = x)
    intro M h
    have e : ∃ x, M x := by
      apply byContradiction
      intro n
      exact n ⟨0,(h 0).mpr ⟨trivial,fun y q => (n ⟨y,q⟩).elim⟩⟩
    obtain ⟨x,p⟩ := e
    refine ⟨x,trivial,funext fun y => propext ⟨?_,fun q => ?_⟩⟩
    · rintro rfl; exact p
    · exact byContradiction (h.ind q p)
  have s : size S = 2 :=
    (count (List.nodup_finRange 2) (fun x => iff_of_true (List.mem_finRange x) trivial)).trans
      List.length_finRange
  have m : G.m S = 2 := Nat.le_antisymm (Nat.le_trans u (Nat.le_of_eq s)) k.1
  exact ⟨G,i,t,l,m,k.2 rfl m⟩

#print axioms edgeExample

end Graph
end
end CW15
