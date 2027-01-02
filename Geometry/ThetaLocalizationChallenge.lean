module
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
@[expose] public section
/-! # Theorems 1.1 and 1.2 and Lemma 13.1. One labelled realization with a relative section.
All categories, weak arrows and localization conditions are given below. -/
/-! ## Cells over parallel boundaries and strict partial compositions -/
namespace WeakUnits.Fibres
universe u v
variable {B : Type u} {X : B → Type v} {directions : Nat} {P : Fin directions → B → B → B → Prop}
abbrev Ops (Y : B → Type v) (P : Fin directions → B → B → B → Prop) := ∀ {i a b c}, P i a b c → Y a → Y b → Y c
def Strict {Y : B → Type v} (m : Ops Y P) : Prop := (∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f) (x : Y a) (y : Y b) (z : Y c), m dc (m ab x y) z = m ae x (m bc y z)) ∧
  (∀ {i j a b c d e f g h k}, i < j → ∀ (ab : P j a b e) (cd : P j c d f) (ef : P i e f k) (ac : P i a c g) (bd : P i b d h) (gh : P j g h k)
      (x : Y a) (y : Y b) (z : Y c) (w : Y d), m ef (m ab x y) (m cd z w) = m gh (m ac x z) (m bd y w))
end WeakUnits.Fibres
namespace WeakUnits.Cells
open WeakUnits.Fibres
universe u
structure Signature (B : Type u) (d : Nat) (directions : Nat := 4) where
  P : Fin directions → B → B → B → Prop
  below : ∀ {i a b c}, P i a b c → i.val < d
  unique : ∀ {i a b c f}, P i a b c → P i a b f → c = f
  triple : ∀ {i a b c e f}, P i a b e → P i b c f → ∃ g, P i e c g ∧ P i a f g
  rect : ∀ {i j a b c d e f g h}, i < j → P j a b e → P j c d f → P i a c g → P i b d h → ∃ k, P i e f k ∧ P j g h k
variable {B C E : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions} {U : Signature E d directions}
structure Layer (S : Signature B d directions) where
  X : B → Type u
  op : Ops X S.P
  laws : Strict (P := S.P) (Y := X) op
def initial (directions : Nat := 4) : Signature PUnit.{u+1} 0 directions :=
  ⟨fun _ _ _ _ => False, fun h => False.elim h, fun h => False.elim h, fun h => False.elim h, fun _ h => False.elim h⟩
def objects (O : Type u) (directions : Nat := 4) : Layer (initial directions) where
  X _ := O
  op h := False.elim h
  laws := ⟨fun h => False.elim h,fun _ h => False.elim h⟩
namespace Layer
variable (A : Layer S)
structure Ends where
  wall : B
  src : A.X wall
  tgt : A.X wall
inductive Join : Fin directions → A.Ends → A.Ends → A.Ends → Prop
  | low {i a b c} (p : S.P i a b c) (x x' : A.X a) (y y' : A.X b) :
    Join i ⟨a,x,x'⟩ ⟨b,y,y'⟩ ⟨c,A.op p x y,A.op p x' y'⟩
  | top {i : Fin directions} (hi : i.val = d) {a} (x y z : A.X a) : Join i ⟨a,x,y⟩ ⟨a,y,z⟩ ⟨a,x,z⟩
theorem bound {i a b c} (p : A.Join i a b c) : i.val < d+1 := by
  cases p with
  | low p => exact Nat.lt_succ_of_lt (S.below p)
  | top h => exact Nat.lt_succ_of_le (Nat.le_of_eq h)
theorem unique {i a b c f} (p : A.Join i a b c) (q : A.Join i a b f) : c = f := by
  cases p with
  | low p => cases q with
    | low q => cases S.unique p q; rfl
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
  | top h => cases q with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => rfl
theorem triple {i a b c e f} (ab : A.Join i a b e) (bc : A.Join i b c f) :
    ∃ g, A.Join i e c g ∧ A.Join i a f g := by
  cases ab with
  | low p x x' y y' => cases bc with
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
    | low q _ _ z z' =>
      obtain ⟨_,r,s⟩ := S.triple p q
      refine ⟨_, .low r _ _ _ _, ?_⟩
      have h := A.laws.1 p r q s x y z
      have h' := A.laws.1 p r q s x' y' z'
      dsimp only at h h'
      rw [h,h']
      exact .low s _ _ _ _
  | top h => cases bc with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => exact ⟨_,.top h _ _ _,.top h _ _ _⟩
theorem rect {i j a b c e f g h l} (ij : i < j) (ab : A.Join j a b f) (ce : A.Join j c e g) (ac : A.Join i a c h) (be : A.Join i b e l) :
    ∃ k, A.Join i f g k ∧ A.Join j h l k := by
  have lt : i.val < d := Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ (A.bound ab))
  cases ab with
  | low p x x' y y' => cases ce with
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
    | low q z z' w w' => cases ac with
      | top h => exact (Nat.ne_of_lt lt h).elim
      | low r => cases be with
        | top h => exact (Nat.ne_of_lt lt h).elim
        | low s =>
          obtain ⟨_,t,u⟩ := S.rect ij p q r s
          refine ⟨_,.low t _ _ _ _,?_⟩
          have l := A.laws.2 ij p q t r s u x y z w
          have l' := A.laws.2 ij p q t r s u x' y' z' w'
          dsimp only at l l'
          rw [l,l']
          exact .low u _ _ _ _
  | top h => cases ce with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => cases ac with
      | top s => exact (Nat.ne_of_lt lt s).elim
      | low r => cases be with
        | top s => exact (Nat.ne_of_lt lt s).elim
        | low s =>
          cases S.unique r s
          exact ⟨_,.low r _ _ _ _,.top h _ _ _⟩
def next : Signature A.Ends (d+1) directions := ⟨A.Join,A.bound,A.unique,A.triple,A.rect⟩
end Layer
/-! ## Free extension by typed binary products, modulo associativity and interchange -/
inductive Term (S : Signature B d directions) (G : B → Type u) : B → Type u
  | gen {a} (x : G a) : Term S G a
  | mul {i a b c} (p : S.P i a b c) : Term S G a → Term S G b → Term S G c
variable {G : B → Type u}
inductive Eqn : ∀ {a}, Term S G a → Term S G a → Prop
  | same {a} (p : Term S G a) : Eqn p p
  | sym {a} {x y : Term S G a} : Eqn x y → Eqn y x
  | seq {a} {x y z : Term S G a} : Eqn x y → Eqn y z → Eqn x z
  | cong {i a b c} (p : S.P i a b c) {x x' : Term S G a} {y y' : Term S G b} :
    Eqn x x' → Eqn y y' → Eqn (.mul p x y) (.mul p x' y')
  | assoc {i a b c d e f} (p : S.P i a b d) (q : S.P i d c f)
      (r : S.P i b c e) (s : S.P i a e f) (x : Term S G a) (y : Term S G b) (z : Term S G c) :
    Eqn (.mul q (.mul p x y) z) (.mul s x (.mul r y z))
  | exchange {i j a b c d e f g h k} (ij : i < j)
      (p : S.P j a b e) (q : S.P j c d f) (r : S.P i e f k) (s : S.P i a c g) (t : S.P i b d h) (u : S.P j g h k)
      (x : Term S G a) (y : Term S G b) (z : Term S G c) (w : Term S G d) :
    Eqn (.mul r (.mul p x y) (.mul q z w)) (.mul u (.mul s x z) (.mul t y w))
def laws (S : Signature B d directions) (G : B → Type u) (a : B) : Setoid (Term S G a) := ⟨Eqn,⟨.same,.sym,.seq⟩⟩
def node {i a b c} (p : S.P i a b c) : Quotient (laws S G a) → Quotient (laws S G b) → Quotient (laws S G c) :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (.mul p x y)) (fun _ _ _ _ h k => Quotient.sound (Eqn.cong p h k))
def free (S : Signature B d directions) (G : B → Type u) : Layer S where
  X a := Quotient (laws S G a)
  op p := node p
  laws := by
    constructor
    · intro i a b c d e f p q r s x y z
      exact Quotient.inductionOn₃ x y z fun _ _ _ => Quotient.sound (Eqn.assoc p q r s _ _ _)
    · intro i j a b c d e f g h k ij p q r s t u x y z w
      induction w using Quotient.inductionOn with | _ w =>
      exact Quotient.inductionOn₃ x y z fun _ _ _ => Quotient.sound (Eqn.exchange ij p q r s t u _ _ _ w)
def Preserves (Y Z : Layer S) (f : ∀ a, Y.X a → Z.X a) : Prop := ∀ {i a b c} (p : S.P i a b c) (x : Y.X a) (y : Y.X b),
    f c (Y.op p x y) = Z.op p (f a x) (f b y)
structure FaceMap (S : Signature B d directions) (T : Signature C d directions) where
  map : B → C
  joint : ∀ {i a b c}, S.P i a b c → T.P i (map a) (map b) (map c)
namespace FaceMap
variable (f : FaceMap S T)
def ident (S : Signature B d directions) : FaceMap S S := ⟨id, fun h => h⟩
def pull (Y : Layer T) : Layer S where
  X a := Y.X (f.map a)
  op p := Y.op (f.joint p)
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ p q r s
      exact Y.laws.1 (f.joint p) (f.joint q) (f.joint r) (f.joint s)
    · intro _ _ _ _ _ _ _ _ _ _ _ ij p q r s t u
      exact Y.laws.2 ij (f.joint p) (f.joint q) (f.joint r)
        (f.joint s) (f.joint t) (f.joint u)
end FaceMap
structure Four where
  O : Type u
  one : Layer (objects O).next
  two : Layer one.next
  three : Layer two.next
  four : Layer three.next
/-! ## Identity actions and isomorphisms in successive ordinary truncations -/
abbrev Parallel (A : Layer S) := ∀ b, A.X b → A.X b → Prop
variable {X : Layer S} (Y : Layer X.next) (i : Fin directions) (h : i.val = d)
abbrev Hom (Y : Layer X.next) {a} (x y : X.X a) := Y.X ⟨a,x,y⟩
def times {a} {x y z : X.X a} : Hom Y x y → Hom Y y z → Hom Y x z := Y.op (i := i) (Layer.Join.top h x y z)
def Acts (R : Parallel Y) {a} {x : X.X a} (e : Hom Y x x) : Prop := (∀ (y : X.X a) (f : Hom Y x y), R _ (times Y i h e f) f) ∧
  (∀ (y : X.X a) (f : Hom Y y x), R _ (times Y i h f e) f)
def HasUnits (R : Parallel Y) : Prop := ∀ a (x : X.X a), ∃ e : Hom Y x x, Acts Y i h R e
def Adjacent (R : Parallel Y) : Parallel X := fun _ x y => ∃ f : Hom Y x y, ∃ g : Hom Y y x,
    Acts Y i h R (times Y i h f g) ∧ Acts Y i h R (times Y i h g f)
namespace Four
variable (A : Four)
def equal4 : Parallel A.four := fun _ => Eq
def rel3 : Parallel A.three := Adjacent A.four 3 rfl A.equal4
def rel2 : Parallel A.two := Adjacent A.three 2 rfl A.rel3
def rel1 : Parallel A.one := Adjacent A.two 1 rfl A.rel2
end Four
def CompatibleUnits (Y : Layer X.next) (i : Fin directions) (h : i.val = d) (R : Parallel Y) : Prop :=
  ∀ {j a b c} (p : S.P j a b c) (x : X.X a) (y : X.X b) (e : Hom Y x x) (f : Hom Y y y), Acts Y i h R e → Acts Y i h R f →
      Acts Y i h R (x := X.op p x y) (Y.op (.low p x x y y) e f)
def FaceMap.seq (f : FaceMap S T) (g : FaceMap T U) : FaceMap S U := ⟨fun x => g.map (f.map x),fun h => g.joint (f.joint h)⟩
structure Step (f : FaceMap S T) (X : Layer S) (Y : Layer T) where
  val : ∀ a, X.X a → Y.X (f.map a)
  mult : Preserves X (f.pull Y) val
namespace Step
variable {f : FaceMap S T} {g : FaceMap T U} {X : Layer S} {Y : Layer T} {Z : Layer U}
def next (p : Step f X Y) : FaceMap X.next Y.next where
  map a := ⟨f.map a.wall,p.val _ a.src,p.val _ a.tgt⟩
  joint := by
    intro i a b c h
    cases h with
    | low r x y z w =>
      have e := p.mult r x z
      have e' := p.mult r y w
      dsimp only at e e' ⊢
      rw [e,e']
      exact .low (f.joint r) _ _ _ _
    | top hi => exact .top hi _ _ _
def ident (X : Layer S) : Step (FaceMap.ident S) X X := ⟨fun _ => id,fun _ _ _ => rfl⟩
def seq (p : Step f X Y) (q : Step g Y Z) : Step (f.seq g) X Z where
  val a x := q.val _ (p.val a x)
  mult := by
    intro i a b c r x y
    exact (congrArg (q.val _) (p.mult r x y)).trans (q.mult (f.joint r) _ _)
end Step
def onObjects (f : B → C) : Step (FaceMap.ident initial) (objects B) (objects C) := ⟨fun _ => f,fun h => False.elim h⟩
/-! ## Strict maps and the recursive tests for preserving units and detecting equivalences -/
structure StrictMap (A B : Four) where
  obj : A.O → B.O
  one : Step (onObjects obj).next A.one B.one
  two : Step one.next A.two B.two
  three : Step two.next A.three B.three
  four : Step three.next A.four B.four
namespace StrictMap
variable {A B C : Four.{u}}
def ident (A : Four) : StrictMap A A := ⟨id,Step.ident _,Step.ident _,Step.ident _,Step.ident _⟩
def seq (p : StrictMap A B) (q : StrictMap B C) : StrictMap A C := ⟨fun x => q.obj (p.obj x),p.one.seq q.one,p.two.seq q.two,
   p.three.seq q.three,p.four.seq q.four⟩
def Keeps {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {b : FaceMap S T} {X : Layer S} {Y : Layer T} {U : Layer X.next} {V : Layer Y.next} (p : Step b X Y) (q : Step p.next U V)
    (i : Fin directions) (h : i.val = d) (R : Parallel U) (R' : Parallel V) : Prop := ∀ a (x : X.X a) (e : Hom U x x), Acts U i h R e →
    Acts V i h R' (x := p.val a x) (q.val _ e)
variable {f : StrictMap A B} {g : StrictMap B C}
structure Unital (f : StrictMap A B) : Prop where
  one : Keeps (onObjects f.obj) f.one 0 rfl A.rel1 B.rel1
  two : Keeps f.one f.two 1 rfl A.rel2 B.rel2
  three : Keeps f.two f.three 2 rfl A.rel3 B.rel3
  four : Keeps f.three f.four 3 rfl A.equal4 B.equal4
theorem unital_id (A : Four) : Unital (ident A) := ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem unital_seq (hf : Unital f) (hg : Unital g) : Unital (f.seq g) := ⟨fun a x e h => hg.one _ _ _ (hf.one a x e h),
   fun a x e h => hg.two _ _ _ (hf.two a x e h), fun a x e h => hg.three _ _ _ (hf.three a x e h),
   fun a x e h => hg.four _ _ _ (hf.four a x e h)⟩
structure OnFibre {X Y : Type u} (p : X → Y) (R : X → X → Prop) (S : Y → Y → Prop) : Prop where
  detects : ∀ x y, R x y ↔ S (p x) (p y)
  onto : ∀ y, ∃ x, S (p x) y
def rel0 (A : Four) : A.O → A.O → Prop := Adjacent A.one ⟨0,Nat.zero_lt_succ 3⟩ rfl A.rel1 PUnit.unit
structure Weak (f : StrictMap A B) : Prop where
  obj : OnFibre f.obj (rel0 A) (rel0 B)
  one : ∀ a, OnFibre (f.one.val a) (A.rel1 a) (B.rel1 _)
  two : ∀ a, OnFibre (f.two.val a) (A.rel2 a) (B.rel2 _)
  three : ∀ a, OnFibre (f.three.val a) (A.rel3 a) (B.rel3 _)
  four : ∀ a, Function.Injective (f.four.val a) ∧ Function.Surjective (f.four.val a)
end StrictMap
end WeakUnits.Cells
/-! ## The lower-dimensional tests on free resolutions of a point -/
namespace WeakUnits.Cells.Native
variable {B C : Type} {d directions : Nat} {S : Signature B d directions} {i : Fin directions} {a b c : B} {A : Layer S}
abbrev bd (u v : A.X a) : A.Ends := ⟨a,u,v⟩
abbrev low (p : S.P i a b c) (r s : A.X a) (t u : A.X b) :
    A.next.P i (bd r s) (bd t u) (bd (A.op p r t) (A.op p s u)) := Layer.Join.low p r s t u
abbrev high (h : d < directions) (p q r : A.X a) : A.next.P ⟨d,h⟩ (bd p q) (bd q r) (bd p r) := Layer.Join.top (A := A) (i := ⟨d,h⟩) rfl p q r
namespace Slice
def signature (d : Nat) : Signature Unit d directions :=
  ⟨fun _ _ _ _ => False, fun h => False.elim h, fun h => False.elim h, fun h => False.elim h, fun _ h => False.elim h⟩
def atWall (S : Signature B d directions) (a : B) : FaceMap (signature (directions := directions) d) S := ⟨fun _ => a,fun h => False.elim h⟩
end Slice
end WeakUnits.Cells.Native
variable {width : Nat}
namespace WeakUnits.Cells.Native.Labels
section
variable {B C : Type} {d : Nat} {S : Signature B d width} {T : Signature C d width} {a : B} {b : C} {A : Layer S} {A' : Layer T}
namespace OneMap
variable {L : Layer A.next} {K : Layer A'.next}
def DK (h : d < width) (u : A.X a → A'.X b) (v : ∀ x y, Cells.Hom L x y → Cells.Hom K (u x) (u y)) : Prop :=
  (∀ y, ∃ x, Adjacent K ⟨d,h⟩ rfl (fun _ => Eq) b (u x) y) ∧ ∀ x y, Function.Injective (v x y) ∧ Function.Surjective (v x y)
end OneMap
namespace Arrays.PointModel
def indiscrete (S : Signature B d width) : Layer S where
  X _ := Unit
  op _ _ _ := ()
  laws := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
abbrev vertex (d : Nat) (width : Nat := 4) := indiscrete (Slice.signature (directions := width) d)
abbrev level (A : Layer S) := free A.next (fun _ => Unit)
def selectObj (x : A.X a) : Step (Slice.atWall S a) (vertex d width) A := ⟨fun _ _ => x, fun p => False.elim p⟩
abbrev Words (d : Nat) (width : Nat := 4) := level (vertex d width)
abbrev Faces (d : Nat) (width : Nat := 4) := level (Words d width)
end Arrays.PointModel
namespace Binary
open Arrays.PointModel (indiscrete level)
variable {f : FaceMap T S} {i : Fin width} {z : B} {p : Step f A' A} {K : Layer A.next} {Y : Layer K.next} {l : d+1 < width}
    {q : Step p.next (Arrays.PointModel.level A') K} {Z : Layer Y.next} {o : d+2 < width}
    {s : Step q.next (Arrays.PointModel.level (Arrays.PointModel.level A')) Y}
/-- A bijection of sets. -/ def Bij {X Y : Type} (f : X → Y) := Function.Injective f ∧ Function.Surjective f
def right1 (h : d < width) (j : S.P i a (f.map b) z) (m : Step p.next (indiscrete A'.next) K) : Prop :=
  (∀ t, ∃ x y, Adjacent K ⟨d,h⟩ rfl (fun _ => Eq) z (A.op j x (p.val b y)) t) ∧
  ∀ (x x' : A.X a) (y y' : A'.X b), Bij (fun u : Cells.Hom K x x' => K.op (low j x x' (p.val b y) (p.val b y')) u (m.val (bd y y') ()))
def left1 (h : d < width) (j : S.P i (f.map b) a z) (m : Step p.next (indiscrete A'.next) K) : Prop :=
  (∀ t, ∃ y x, Adjacent K ⟨d,h⟩ rfl (fun _ => Eq) z (A.op j (p.val b y) x) t) ∧
  ∀ (y y' : A'.X b) (x x' : A.X a), Bij (fun u : Cells.Hom K x x' => K.op (low j (p.val b y) (p.val b y') x x') (m.val (bd y y') ()) u)
def adjacent2 (K : Layer A.next) (Y : Layer K.next) (h : d < width) (l : d+1 < width) :=
  Adjacent K ⟨d,h⟩ rfl (Adjacent Y ⟨d+1,l⟩ rfl (fun _ => Eq))
def right2 (h : d < width) (l : d+1 < width) (j : S.P i a (f.map b) z) (m : Step q.next (indiscrete (level A').next) Y) : Prop :=
  (∀ t, ∃ x y, adjacent2 K Y h l z (A.op j x (p.val b y)) t) ∧ ∀ (x x' : A.X a) (y y' : A'.X b),
    right1 l (b := bd y y') (low j x x' (p.val b y) (p.val b y')) m
def left2 (h : d < width) (l : d+1 < width) (j : S.P i (f.map b) a z) (m : Step q.next (indiscrete (level A').next) Y) : Prop :=
  (∀ t, ∃ y x, adjacent2 K Y h l z (A.op j (p.val b y) x) t) ∧ ∀ (y y' : A'.X b) (x x' : A.X a),
    left1 l (b := bd y y') (low j (p.val b y) (p.val b y') x x') m
def adjacent3 (K : Layer A.next) (Y : Layer K.next) (Z : Layer Y.next)
    (h : d < width) (l : d+1 < width) (o : d+2 < width) := Adjacent K ⟨d,h⟩ rfl (adjacent2 Y Z l o)
def right3 (h : d < width) (l : d+1 < width) (o : d+2 < width) (j : S.P i a (f.map b) z)
    (m : Step s.next (indiscrete (level (level A')).next) Z) : Prop := (∀ t, ∃ x y, adjacent3 K Y Z h l o z (A.op j x (p.val b y)) t) ∧
  ∀ (x x' : A.X a) (y y' : A'.X b), right2 l o (b := bd y y') (low j x x' (p.val b y) (p.val b y')) m
def left3 (h : d < width) (l : d+1 < width) (o : d+2 < width) (j : S.P i (f.map b) a z)
    (m : Step s.next (indiscrete (level (level A')).next) Z) : Prop := (∀ t, ∃ y x, adjacent3 K Y Z h l o z (A.op j (p.val b y) x) t) ∧
  ∀ (y y' : A'.X b) (x x' : A.X a), left2 l o (b := bd y y') (low j (p.val b y) (p.val b y') x x') m
end Binary
end
namespace Arrays.PointModel
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S} {a : B} {L : Layer A.next} {K : Layer L.next}
structure Choice2 (h : d < width) (j : d+1 < width) (x : A.X a) (K : Layer L.next) where
  arrows : Step (selectObj x).next (Words d width) L
  cells : Step arrows.next (indiscrete (Words d width).next) K
  units : ∀ b (t : (Words d width).X b), Acts L ⟨d,h⟩ rfl
    (Adjacent K ⟨d+1,j⟩ rfl (fun _ => Eq)) (a := a) (x := x) (arrows.val b t)
  loops : ∀ b (t : (Words d width).X b), Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) (a := bd x x) (x := arrows.val b t) (cells.val (bd t t) ())
structure Choice3 (h : d < width) (j : d+1 < width) (l : d+2 < width) (x : A.X a) (Y : Layer K.next) where
  arrows : Step (selectObj x).next (Words d width) L
  faces : Step arrows.next (Faces d width) K
  cells : Step faces.next (indiscrete (Faces d width).next) Y
  units : ∀ b (t : (Words d width).X b), Acts L ⟨d,h⟩ rfl (Binary.adjacent2 K Y j l) (a := a) (x := x) (arrows.val b t)
  loops : ∀ b (t : (Words d width).X b) (q : Cells.Hom (Faces d width) t t), Acts K ⟨d+1,j⟩ rfl
    (Adjacent Y ⟨d+2,l⟩ rfl (fun _ => Eq)) (a := bd x x) (x := arrows.val b t) (faces.val (bd t t) q)
  top : ∀ b (q : (Faces d width).X b), Acts Y ⟨d+2,l⟩ rfl (fun _ => Eq) (a := arrows.next.map b) (x := faces.val b q) (cells.val (bd q q) ())
end Arrays.PointModel
namespace Arrays
variable {B : Type} {d : Nat} {S : Signature B d width} {a : B} {A : Layer S}
variable {h : d < width} {x y : A.X a} {L : Layer A.next} {K : Layer L.next} {Y : Layer K.next} {Z : Layer Y.next}
open PointModel
namespace AtOne
open OneMap
def leftObj {h : d < width} (p : Cells.Hom L x x) (q : Cells.Hom L x y) := Cells.times L ⟨d,h⟩ rfl p q
def rightObj {h : d < width} (p : Cells.Hom L x x) (q : Cells.Hom L y x) := Cells.times L ⟨d,h⟩ rfl q p
def leftArr {p : Cells.Hom L x x} (r : Cells.Hom K p p) (q t : Cells.Hom L x y)
    (v : Cells.Hom K q t) : Cells.Hom K (leftObj (h := h) p q) (leftObj (h := h) p t) := K.op (low (high h x x y) p p q t) r v
def rightArr {p : Cells.Hom L x x} (r : Cells.Hom K p p) (q t : Cells.Hom L y x)
    (v : Cells.Hom K q t) : Cells.Hom K (rightObj (h := h) p q) (rightObj (h := h) p t) := K.op (low (high h y x x) q t p p) v r
def Algebraic (h : d < width) (j : d+1 < width) (p : Cells.Hom L x x) (e : Cells.Hom K p p) : Prop :=
  Adjacent K ⟨d+1,j⟩ rfl (fun _ => Eq) (bd x x) (Cells.times L ⟨d,h⟩ rfl p p) p ∧
  (∀ y : A.X a, DK (L := K) (K := K) j (leftObj (h := h) (y := y) p) (leftArr (h := h) e)) ∧
  ∀ y : A.X a, DK (L := K) (K := K) j (rightObj (h := h) (y := y) p) (rightArr (h := h) e)
def Test (h : d < width) (j : d+1 < width) (K : Layer L.next) : Prop := ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ e : Cells.Hom K p p,
    Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) e ∧ Algebraic h j p e
end AtOne
namespace AtTwo
def Algebraic (h : d < width) (j : d+1 < width) (l : d+2 < width) (p : Cells.Hom L x x)
    (r : Choice2 j l p Y) : Prop := Binary.adjacent2 K Y j l (bd x x) (L.op (high h x x x) p p) p ∧
    (∀ y : A.X a, Binary.left2 j l (b := ()) (high h x x y) r.cells) ∧ ∀ y : A.X a, Binary.right2 j l (b := ()) (high h y x x) r.cells
def Test (h : d < width) (j : d+1 < width) (l : d+2 < width) (Y : Layer K.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ t : Choice2 j l p Y, Algebraic h j l p t
end AtTwo
namespace AtThree
def Algebraic (h : d < width) (j : d+1 < width) (l : d+2 < width) (o : d+3 < width) (p : Cells.Hom L x x)
    (r : Choice3 j l o p Z) : Prop := Binary.adjacent3 K Y Z j l o (bd x x) (L.op (high h x x x) p p) p ∧
    (∀ y : A.X a, Binary.left3 j l o (b := ()) (high h x x y) r.cells) ∧ ∀ y : A.X a, Binary.right3 j l o (b := ()) (high h y x x) r.cells
def Test (h : d < width) (j : d+1 < width) (l : d+2 < width) (o : d+3 < width) (Z : Layer Y.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ t : Choice3 j l o p Z, Algebraic h j l o p t
end AtThree
end Arrays
end WeakUnits.Cells.Native.Labels
namespace WeakUnits.Cells.Native.FourNerve
open Labels.Arrays
/-! ## The four weak unit tests with compatibility under lower products -/
structure Intrinsic (U : Four.{0}) : Prop where
  inFour : CompatibleUnits U.four 3 rfl U.equal4
  inThree : CompatibleUnits U.three 2 rfl U.rel3
  inTwo : CompatibleUnits U.two 1 rfl U.rel2
  top : HasUnits U.four 3 rfl U.equal4
  thirdTest : AtOne.Test (by decide) (by decide) U.four
  secondTest : AtTwo.Test (by decide) (by decide) (by decide) U.four
  firstTest : AtThree.Test (by decide) (by decide) (by decide) (by decide) U.four
end WeakUnits.Cells.Native.FourNerve
/-! ## Relative categories, natural weak equivalences and zigzags on small diagrams -/
namespace WeakUnits.Ordinary
universe u v w z
structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d), mul (mul f g) h = mul f (mul g h)
structure Fun (C : Category.{u,v}) (D : Category.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  one : ∀ a, map (C.one a) = D.one (obj a)
  mul : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c), map (C.mul f g) = D.mul (map f) (map g)
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop
structure RelFun (C : Relative.{u,v}) (D : Relative.{w,z})
    extends Fun C.toCategory D.toCategory where
  weak : ∀ {a b} (f : C.Hom a b), C.weak f → D.weak (map f)
section
variable {C : Relative.{u,v}} {D : Relative.{w,z}}
def RelFun.identity (C : Relative) : RelFun C C := ⟨⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl⟩, fun _ w => w⟩
def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E := ⟨⟨fun x => G.obj (F.obj x), fun f => G.map (F.map f),
    fun x => by rw [F.one,G.one], fun f g => by rw [F.mul,G.mul]⟩, fun f h => G.weak _ (F.weak f h)⟩
end
variable {C D E : Relative.{1,0}} {I : Relative.{u,v}}
noncomputable section
structure Change (u v : RelFun I C) where
  val : ∀ x, C.Hom (u.obj x) (v.obj x)
  weak : ∀ x, C.weak (val x)
  natural : ∀ {x y} (f : I.Hom x y), C.mul (u.map f) (val y) = C.mul (val x) (v.map f)
end
end WeakUnits.Ordinary
namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative)
open Native.FourNerve StrictMap
def source : Relative.{1,0} where
  Obj := {A : Four.{0} // Intrinsic A}
  Hom A B := {f : StrictMap A.val B.val // Unital f}
  one A := ⟨ident A.val,unital_id _⟩
  mul f g := ⟨f.val.seq g.val,unital_seq f.property g.property⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := Weak f.val
end WeakUnits.Cells.Algebraic
/-! ## Simplicial homotopy and the mapping test for weak equivalences -/
namespace WeakUnits.Pasting
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
/-- The identity ordinal map. -/ def ident (m : Nat) : Arrow m m := ⟨fun i _ => i, fun _ hi => hi, fun _ _ _ _ h => h⟩
def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k := ⟨fun i h => g.atV _ (f.bound i h), fun i h => g.bound _ (f.bound i h),
   fun i j hi hj h => g.mono _ _ _ _ (f.mono i j hi hj h)⟩
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
end Arrow
structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n), act f (act g x) = act (f.comp g) x
/-- A simplicial map. -/ structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y : Simp} {A B C : Sub X}
def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x), val (X.act f x) (A.stable f h) = Z.act f (val x h)
theorem PartialMap.ext {f g : PartialMap A Z}
    (e : ∀ {m} (x : X.obj m) (h : A.has x), f.val x h = g.val x h) : f = g := by
  cases f; cases g; dsimp at e
  cases funext fun m => funext fun x => funext (@e m x)
  rfl
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L :=
  ⟨fun x h => p.app (f.val x h), fun b x h => by rw [f.natural, p.natural]⟩
def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K :=
  ⟨fun x a => f.val x (h x a), fun b x hx => f.natural b x (h x hx)⟩
def Lifts (p : Map K L) (h : Below A B) : Prop := ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
def TrivialFibration {X Y : Simp} (p : Map X Y) := ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K := ⟨fun x => g.app (f.app x), fun b x => by rw [f.natural, g.natural]⟩
def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 := ⟨fun _ _ => i, fun _ _ => Nat.le_of_lt_succ i.isLt, fun _ _ _ _ _ => Nat.le_refl _⟩
open Cylinder (const)
structure Homotopy (a b : Map X Y) where
  run : ∀ {n}, X.obj n → Arrow n 1 → Y.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t, run (X.act u x) (u.comp t) = Y.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = a.app x
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = b.app x
inductive Homotopic : Map X Y → Map X Y → Prop where
  | step {a b : Map X Y} : Homotopy a b → Homotopic a b
  | symm {a b : Map X Y} : Homotopic a b → Homotopic b a
  | trans {a b c : Map X Y} : Homotopic a b → Homotopic b c → Homotopic a c
def HEquiv (a : Map X Y) := ∃ g : Map Y X, Homotopic (a.thenMap g) (identity X) ∧ Homotopic (g.thenMap a) (identity Y)
theorem Arrow.ext {m n} {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n := ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
def discrete (D : Type) : Simp := ⟨fun _ => D, fun _ => id, fun _ => rfl, fun _ _ _ => rfl⟩
def simplex (n : Nat) : Simp := ⟨fun m => Arrow m n, fun f g => f.comp g, fun _ => rfl, fun _ _ _ => rfl⟩
end WeakUnits.Pasting
namespace WeakUnits.Theta
open WeakUnits.Pasting
structure Cat where
  Obj : Type
  hom : Obj → Obj → Type
  unit : ∀ x, hom x x
  mul : ∀ {x y z}, hom x y → hom y z → hom x z
  left : ∀ {x y} (f : hom x y), mul (unit x) f = f
  right : ∀ {x y} (f : hom x y), mul f (unit y) = f
  assoc : ∀ {x y z t} (f : hom x y) (g : hom y z) (h : hom z t), mul (mul f g) h = mul f (mul g h)
  pt : Obj
  last : ∀ x, hom x pt
  unique : ∀ {x} (f : hom x pt), f = last x
structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n), (act f).app ((act g).app t) = (act (C.mul f g)).app t
variable {C : Cat}
structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n), (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)
def times (K L : Simp) : Simp := ⟨fun n => K.obj n × L.obj n, fun u t => (K.act u t.1,L.act u t.2),
   fun t => Prod.ext (K.ident t.1) (L.ident t.2), fun u v t => Prod.ext (K.comp u v t.1) (L.comp u v t.2)⟩
def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) : Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)
def InjectiveFor (P : ∀ {K L : Simp}, Map K L → Prop) (X : Pre C) : Prop := ∀ {F G : Pre C} (a : Transform F G),
    (∀ y n, Function.Injective (@Map.app _ _ (a.val y) n)) → (∀ y, P (a.val y)) → ∀ b : Transform F X, ∃ c : Transform G X, a.thenMap c = b
end WeakUnits.Theta
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z A B : Simp} {U V : Sub K} {n : Nat}
namespace Track
abbrev slab (K : Simp) := times K (simplex 1)
def line (U : Sub K) : Sub (slab K) := ⟨fun t => U.has t.1, fun u _ h => U.stable u h⟩
def along (p : PartialMap (line U) X) (i : Fin 2) : PartialMap U X :=
  ⟨fun x h => p.val (x,const i _) h,fun u x h => p.natural u (x,const i _) h⟩
theorem mono (u : Below U V) : Below (line U) (line V) := fun t h => u t.1 h
end Track
open Track
namespace PathObject
def ExtendAt (X : Simp) (i : Fin 2) (u : Below U V) := ∀ (a : PartialMap (line U) X) (b : PartialMap V X), along a i = b.restr u →
    ∃ d : PartialMap (line V) X, d.restr (mono u) = a ∧ along d i = b
end PathObject
open PathObject
def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl
namespace Functions
def change (a : Map X Y) (b : Map A B) : Map (functions Y A) (functions X B) where
  app t :=
    { app := fun x => b.app (t.app (a.app x.1,x.2))
      natural := fun u x => (congrArg (fun y => b.app (t.app (y,u.comp x.2))) (a.natural u x.1)).trans
          ((congrArg b.app (t.natural u (a.app x.1,x.2))).trans (b.natural u _)) }
  natural _ _ := rfl
def pre (a : Map X Y) (A) := change a (identity A)
end Functions
def CylinderKan (X : Simp) : Prop := ∀ {K : Simp} {U V : Sub K} (i : Fin 2) (u : Below U V), ExtendAt X i u
def WeakMap (f : Map X Y) : Prop := ∀ {K}, CylinderKan K → HEquiv (Functions.pre f K)
inductive ConnectedBy (X : Simp) : X.obj 0 → X.obj 0 → Prop
  | edge (z : X.obj 1) : ConnectedBy X (X.act (Cylinder.const 0 0) z) (X.act (Cylinder.const 1 0) z)
  | rev {x y} : ConnectedBy X x y → ConnectedBy X y x
  | join {x y z} : ConnectedBy X x y → ConnectedBy X y z → ConnectedBy X x z
def Meets (d : Map X Y) (y : Y.obj 0) : Prop := ∃ x, ConnectedBy Y (d.app x) y
def IdentityFamilies (d : Map X Y) (r : Map Y X) : Prop := ∀ {Z : Simp} (g : Map Z Y), (∀ z : Z.obj 0, Meets d (g.app z)) →
    Homotopic ((g.thenMap r).thenMap d) g
namespace Graph
def collapse (m : Nat) : Arrow m 0 := ⟨fun _ _ => 0, fun _ _ => Nat.le_refl _, fun _ _ _ _ _ => Nat.le_refl _⟩
end Graph
end WeakUnits.Pasting
namespace WeakUnits.Theta
open Pasting
/-! ## The iterated wreath category, with one inner arrow per crossed slot -/
structure Shape (C : Cat) where
  len : Nat
  slot : Fin len → C.Obj
variable {C : Cat} {m n k : Nat}
def Cross (f : Arrow m n) (i : Fin m) (j : Fin n) : Prop := f.atV i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧ j.val < f.atV (i.val + 1) i.isLt
theorem cross_id {i j : Fin m} (h : Cross (Arrow.ident m) i j) : i = j := Fin.ext (Nat.le_antisymm h.1 (Nat.le_of_lt_succ h.2))
theorem self (i : Fin m) : Cross (Arrow.ident m) i i := ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
theorem same_slot {f : Arrow m n} {i i' : Fin m} {j : Fin n}
    (a : Cross f i j) (b : Cross f i' j) : i = i' := by
  have bound {r s} (h : Cross f r j) (k : Cross f s j) : s.val ≤ r.val := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_lt_of_ge (Nat.le_trans (f.mono _ _ _ _ lt) k.1) h.2
  exact Fin.ext (Nat.le_antisymm (bound b a) (bound a b))
theorem compose_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {j : Fin n} {l : Fin k}
    (a : Cross f i j) (b : Cross g j l) : Cross (f.comp g) i l := ⟨Nat.le_trans (g.mono _ _ _ _ a.1) b.1,
    Nat.lt_of_lt_of_le b.2 (g.mono _ _ _ _ a.2)⟩
theorem slot_exists {g : Arrow n k} (l : Fin k) (p q : Nat) (hp : p ≤ n) (hq : q ≤ n) (lo : g.atV p hp ≤ l.val) (hi : l.val < g.atV q hq) :
    ∃ j : Fin n, p ≤ j.val ∧ j.val < q ∧ Cross g j l := by
  induction q with
  | zero =>
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (g.mono _ _ _ _ (Nat.zero_le _)) lo) hi)
  | succ q ih =>
    have hq' := Nat.le_of_lt (show q < n from hq)
    by_cases last : l.val < g.atV q hq'
    · obtain ⟨j,h,k,b⟩ := ih hq' last
      exact ⟨j,h,Nat.lt_succ_of_lt k,b⟩
    have le : p ≤ q := by
      apply Nat.le_of_not_gt
      intro lt
      exact Nat.not_lt_of_ge (Nat.le_trans (g.mono _ _ _ _ lt) lo) hi
    exact ⟨⟨q,hq⟩,le,Nat.lt_succ_self _,Nat.le_of_not_gt last,hi⟩
theorem split_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {l : Fin k}
    (h : Cross (f.comp g) i l) : ∃ j, Cross f i j ∧ Cross g j l := by
  obtain ⟨j,a,b,c⟩ := slot_exists (g := g) l _ _ (f.bound _ (Nat.le_of_lt i.isLt))
    (f.bound _ i.isLt) h.1 h.2
  exact ⟨j,⟨a,b⟩,c⟩
structure Hom (X Y : Shape C) where
  outer : Arrow X.len Y.len
  inner : ∀ i j, Cross outer i j → C.hom (X.slot i) (Y.slot j)
variable {X Y Z T : Shape C}
theorem Hom.ext {f g : Hom X Y} (eq : f.outer = g.outer)
    (h : ∀ i j a b, f.inner i j a = g.inner i j b) : f = g := by
  cases f
  cases g
  dsimp at eq h
  subst_vars
  cases funext fun i => funext fun j => funext fun e => h i j e e
  rfl
def unit (X : Shape C) : Hom X X := ⟨Arrow.ident _, fun i _ h => (cross_id h) ▸ C.unit (X.slot i)⟩
noncomputable def mul (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  outer := f.outer.comp g.outer
  inner i k h :=
    let j := Classical.choose (split_cross h)
    let pair := Classical.choose_spec (split_cross h)
    C.mul (f.inner i j pair.1) (g.inner j k pair.2)
theorem component (f : Hom X Y) (g : Hom Y Z) (i j k) (a : Cross f.outer i j) (b : Cross g.outer j k) (h : Cross (mul f g).outer i k) :
    (mul f g).inner i k h = C.mul (f.inner i j a) (g.inner j k b) := by
  have same (j' : Fin Y.len) (a' : Cross f.outer i j') (b' : Cross g.outer j' k) :
      C.mul (f.inner i j' a') (g.inner j' k b') = C.mul (f.inner i j a) (g.inner j k b) := by
    obtain rfl := same_slot b' b
    rfl
  exact same _ (Classical.choose_spec (split_cross h)).1 (Classical.choose_spec (split_cross h)).2
theorem left (f : Hom X Y) : mul (unit X) f = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i i j (self i) b a).trans (C.left _)
theorem right (f : Hom X Y) : mul f (unit Y) = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i j j b (self j) a).trans (C.right _)
theorem assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z T) : mul (mul f g) h = mul f (mul g h) := by
  refine Hom.ext rfl ?_
  intro i l a b
  obtain ⟨k,fgi,hk⟩ := split_cross (f := f.outer.comp g.outer) (g := h.outer) a
  obtain ⟨j,fi,gj⟩ := split_cross fgi
  erw [component _ _ _ _ _ fgi hk, component _ _ _ _ _ fi gj, component f (mul g h) _ _ _ fi (compose_cross gj hk), component g h _ _ _ gj hk]
  exact C.assoc _ _ _
def horizontal (C : Cat) (m : Nat) : Shape C := ⟨m,fun _ => C.pt⟩
def lift (X : Shape C) (f : Arrow X.len m) : Hom X (horizontal C m) := ⟨f,fun i _ _ => C.last (X.slot i)⟩
theorem lift_unique (f : Hom X (horizontal C m)) : f = lift X f.outer := Hom.ext rfl (fun _ _ a _ => C.unique (f.inner _ _ a))
theorem horizontal_ext {f g : Hom X (horizontal C m)} (h : f.outer = g.outer) : f = g :=
  (lift_unique f).trans ((congrArg (lift X) h).trans (lift_unique g).symm)
noncomputable def wreath (C : Cat) : Cat := ⟨Shape C, Hom, unit, mul, left, right, assoc, horizontal C 0,
    fun X => lift X (Graph.collapse _), fun f => horizontal_ext
      (Arrow.ext fun i h => Nat.eq_zero_of_le_zero (f.outer.bound i h))⟩
/-- The terminal category Θ₀. -/ def base : Cat :=
  ⟨Unit, fun _ _ => Unit, fun _ => (), fun _ _ => (), fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, (), fun _ => (), fun _ => rfl⟩
noncomputable def theta : Nat → Cat
  | 0 => base
  | n+1 => wreath (theta n)
namespace Collapse.Wreath
def susp (x : C.Obj) : Shape C := ⟨1,fun _ => x⟩
end Collapse.Wreath
namespace Strings
open Collapse.Wreath
variable {x y z : C.Obj}
abbrev pt (C : Cat) := horizontal C 0
def vertex (X : Shape C) (i : Nat) (hi : i ≤ X.len) : Hom (pt C) X :=
  ⟨⟨fun _ _ => i,fun _ _ => hi,fun _ _ _ _ _ => Nat.le_refl _⟩,fun j => Fin.elim0 j⟩
theorem point_one {p q : Hom (pt C) X} (h : p.outer.first = q.outer.first) : p = q := by
  refine Hom.ext (Arrow.ext ?_) (fun i => Fin.elim0 i)
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact h
def source (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 0 (Nat.zero_le _)
def target (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 1 (Nat.le_refl _)
def up (f : C.hom x y) : Hom (susp x) (susp y) := ⟨Arrow.ident 1,fun _ _ _ => f⟩
theorem up_unit (x : C.Obj) : up (C.unit x) = unit (susp x) := by
  refine Hom.ext rfl ?_
  intro i j h _
  obtain rfl := cross_id h
  rfl
theorem up_mul (f : C.hom x y) (g : C.hom y z) : mul (up f) (up g) = up (C.mul f g) := by
  refine Hom.ext rfl ?_
  intro i j h k
  obtain rfl := cross_id k
  exact component (up f) (up g) i i i (self i) (self i) h
end Strings
end WeakUnits.Theta
/-! ## The lifting test for restriction along a union of representables -/
namespace WeakUnits.Theta.Site
structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z), res f (res g t) = res (C.mul f g) t
variable {C : Cat} {X Y K L : SetPre C}
def yo {C : Cat} (x : C.Obj) : SetPre C := ⟨fun y => C.hom y x, C.mul, C.left, fun f g t => (C.assoc f g t).symm⟩
structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)
structure Part (X : SetPre C) where
  has : ∀ {x}, X.obj x → Prop
  stable : ∀ {x y} (f : C.hom x y) {s : X.obj y}, has s → has (X.res f s)
def full (X : SetPre C) : Part X := ⟨fun _ => True, fun _ _ _ => trivial⟩
def Below (A B : Part X) : Prop := ∀ {x} (s : X.obj x), A.has s → B.has s
variable {A B D : Part X}
structure Label (A : Part X) (K : SetPre C) where
  val : ∀ {x} (s : X.obj x), A.has s → K.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y) (h : A.has s), val (X.res f s) (A.stable f h) = K.res f (val s h)
namespace Label
def post (a : Label A K) (p : NatMap K L) : Label A L := ⟨fun x h => p.app (a.val x h), fun f x h => by rw [a.natural,p.natural]⟩
def restr (b : Label B K) (h : Below A B) : Label A K := ⟨fun x e => b.val x (h x e), fun f x e => b.natural f _ (h x e)⟩
end Label
def Lifts (p : NatMap K L) (h : Below A B) : Prop := ∀ (a : Label A K) (b : Label B L), a.post p = b.restr h →
    ∃ s : Label B K, s.restr h = a ∧ s.post p = b
variable {Y₀ : Pasting.Simp} {U V : Pasting.Sub Y₀}
def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C := ⟨fun x => Pasting.PartialMap V (T.obj x), fun f s => s.post (T.act f),
   fun _ => Pasting.PartialMap.ext fun _ _ => T.ident _, fun f g _ => Pasting.PartialMap.ext fun _ _ => T.comp f g _⟩
def test (T : Pre C) (u : Pasting.Below U V) : NatMap (power T V) (power T U) := ⟨fun s => Pasting.PartialMap.restr s u, fun _ _ => rfl⟩
def Exact (T : Pre C) (A B : Part X) : Prop := ∃ h : Below A B, ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (u : Pasting.Below U V),
    Lifts (test T u) h
end WeakUnits.Theta.Site
namespace WeakUnits.Theta
open Pasting (Arrow)
variable {n : Nat}
namespace Strings
def endpoints (i j : Nat) (h : i ≤ j) (k : j ≤ n) : Arrow 1 n where
  atV a _ := if a = 0 then i else j
  bound _ _ := by split; exact Nat.le_trans h k; exact k
  mono a b _ _ e := by
    split <;> split
    · exact Nat.le_refl _
    · exact h
    · rename_i ha hb
      exact False.elim (ha (Nat.eq_zero_of_le_zero (Nat.le_trans e (Nat.le_of_eq hb))))
    · exact Nat.le_refl _
end Strings
end WeakUnits.Theta
namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}
/-! ## Inert globes, horizontal completeness on each suspension, and top fibres -/
structure Cells (C : Cat) where
  disk : C.Obj → Prop
  inert : ∀ {x y}, C.hom x y → Prop
def step (s : Cells C) : Cells (wreath C) where
  disk x := x.len ≤ 1 ∧ ∀ i, s.disk (x.slot i)
  inert f := (∀ i h, f.outer.atV i h = f.outer.first + i) ∧ ∀ i j h, s.inert (f.inner i j h)
def cells : (n : Nat) → Cells (theta n) := Nat.rec (motive := fun n => Cells (theta n)) ⟨fun _ => True,fun _ => True⟩ (fun _ s => step s)
def Core (z : (theta n).Obj) (A : Part (yo z)) : Prop := ∀ {x} (f : (theta n).hom x z), A.has f ↔
    ∃ y, ∃ a : (theta n).hom x y, ∃ b : (theta n).hom y z, (cells n).disk y ∧ (cells n).inert b ∧ (theta n).mul a b = f
def Segal (T : Pre (theta n)) : Prop := InjectiveFor WeakMap T ∧ ∀ z A, Core z A → Exact T A (full _)
open Strings Collapse.Wreath
variable {X : Pre (wreath C)} {m : Nat}
def axisLast (i j : Nat) (h : i ≤ j) : Arrow 1 j := endpoints i j h (Nat.le_refl j)
def face (X : Pre (wreath C)) (f : Arrow m n) : Map (X.obj (horizontal C n)) (X.obj (horizontal C m)) := X.act (lift (horizontal C m) f)
def Axis (X : Pre (wreath C)) : Prop :=
  let d := face X (Graph.collapse 1)
  IdentityFamilies d (face X (Arrow.pick (0 : Fin 2))) ∧ ∀ t : (X.obj (horizontal C 3)).obj 0,
    Meets d ((face X (endpoints 0 2 (Nat.le.step (Nat.le_succ 0)) (Nat.le_succ _))).app t) →
    Meets d ((face X (axisLast 1 3 (Nat.le.step (Nat.le_succ _)))).app t) →
    Meets d ((face X (endpoints 1 2 (Nat.le_succ _) (Nat.le_succ _))).app t)
def inner (X : Pre (wreath C)) : Pre C where
  obj x := X.obj (susp x)
  act f := X.act (up f)
  ident {x _} t := by rw [up_unit]; exact X.ident t
  comp f g t := (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (up_mul f g))
def Axes : (n : Nat) → Pre (theta n) → Prop
  | 0, _ => True
  | n+1, T => Axis (C := theta n) T ∧ Axes n (inner T)
abbrev Objects (X : Pre (wreath C)) := (X.obj (pt C)).obj 0
def fibre (X : Pre (wreath C)) (a b : Objects X) (x : C.Obj) : Simp where
  obj m := {v : (X.obj (susp x)).obj m //
    (X.act (source x)).app v = (X.obj (pt C)).act (Graph.collapse m) a ∧ (X.act (target x)).app v = (X.obj (pt C)).act (Graph.collapse m) b}
  act u v := ⟨(X.obj (susp x)).act u v.val, ((X.act (source x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.1).trans ((X.obj (pt C)).comp u _ a)), ((X.act (target x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.2).trans ((X.obj (pt C)).comp u _ b))⟩
  ident v := Subtype.ext ((X.obj (susp x)).ident v.val)
  comp u w v := Subtype.ext ((X.obj (susp x)).comp u w v.val)
theorem fixed {x y : C.Obj} (X : Pre (wreath C)) (f : C.hom x y) (i : Nat) (h : i ≤ 1) (t : (X.obj (susp y)).obj m) :
    (X.act (vertex (susp x) i h)).app ((X.act (up f)).app t) = (X.act (vertex (susp y) i h)).app t :=
  (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (point_one rfl))
def hom (X : Pre (wreath C)) (a b : Objects X) : Pre C where
  obj := fibre X a b
  act f := {
    app := fun t => ⟨(X.act (up f)).app t.val, (fixed X f 0 (Nat.le_succ _) t.val).trans t.property.1,
      (fixed X f 1 (Nat.le_of_eq rfl) t.val).trans t.property.2⟩
    natural := fun u t => Subtype.ext ((X.act (up f)).natural u t.val) }
  ident t := Subtype.ext ((inner X).ident t.val)
  comp f g t := Subtype.ext ((inner X).comp f g t.val)
def Top : (n : Nat) → Pre (theta n) → Prop := Nat.rec (motive := fun n => Pre (theta n) → Prop)
    (fun T => ∃ (D : Type) (p : Map (T.obj ()) (discrete D)), HEquiv p)
    (fun n recTop T => ∀ a b : Objects (C := theta n) T, recTop (hom T a b))
def Models (T : Pre (theta n)) : Prop := Segal T ∧ Axes n T ∧ Top n T
end
end WeakUnits.Theta.Direct
namespace WeakUnits.Theta.Positive.Rect.Direct
open Ordinary (Relative)
open Pasting (WeakMap)
noncomputable section
variable {C : Cat}
def category (P : Pre C → Prop) : Relative.{1,0} where
  Obj := {X : Pre C // P X}
  Hom X Y := Transform X.val Y.val
  one _ := Transform.id _
  mul f g := f.thenMap g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ t, WeakMap (f.val t)
end
end WeakUnits.Theta.Positive.Rect.Direct
namespace WeakUnits.Tamsamani
open Ordinary (Relative RelFun Change)
def DetectsWeak {C D : Relative.{1,0}} (F : RelFun C D) : Prop := ∀ {X Y} (f : C.Hom X Y), D.weak (F.map f) ↔ C.weak f
end WeakUnits.Tamsamani
namespace WeakUnits.Theta.Direct
noncomputable section
open WeakUnits.Theta.Positive Cells.Algebraic
open Ordinary (RelFun)
open Tamsamani (DetectsWeak)
def spaces (n : Nat) := Rect.Direct.category (C := theta n) Models
open Site
/-! ## Globular labels in the actual iterated hom fibres -/
open WeakUnits.Cells Collapse.Wreath
variable {B : Type} {d n : Nat} {S : Signature B d} {A : Layer S}
abbrev Names (A : Layer S) (Y : B → Pre (theta n)) := ∀ b, A.X b → ((Y b).obj (theta n).pt).obj 0
def Reads {Y : B → Pre (theta n)} (R : Parallel A) (l : Names A Y) := ∀ b, StrictMap.OnFibre (l b) (R b) (Pasting.ConnectedBy _)
def rooms {Y : B → Pre (theta (n+1))} (l : Names A Y) (b : A.Ends) : Pre (theta n) := hom (C := theta n) (Y b.wall) (l _ b.src) (l _ b.tgt)
structure GlobeLabels (U : Four.{0}) (X : Pre (theta 4)) where
  l₀ : Names (objects U.O) (fun _ => X)
  l₁ : Names U.one (rooms (n := 3) l₀)
  l₂ : Names U.two (rooms (n := 2) l₁)
  l₃ : Names U.three (rooms (n := 1) l₂)
  l₄ : Names U.four (rooms (n := 0) l₃)
  r₀ : Reads (A := objects U.O) (n := 4) (Y := fun _ => X) (fun _ => StrictMap.rel0 U) l₀
  r₁ : Reads U.rel1 l₁
  r₂ : Reads U.rel2 l₂
  r₃ : Reads U.rel3 l₃
  r₄ : Reads U.equal4 l₄
def Labelled (F : RelFun source (spaces 4)) :=
  ∃ L : ∀ X : source.Obj, GlobeLabels X.val (F.obj X).val, ∀ {X Y : source.Obj} (f : source.Hom X Y),
    let g := (F.map f).val
    (∀ x : X.val.O, (g (theta 4).pt).app ((L X).l₀ .unit x) = (L Y).l₀ .unit (f.val.obj x)) ∧
    (∀ b x, (g (susp (theta 3).pt)).app ((L X).l₁ b x).val = ((L Y).l₁ _ (f.val.one.val b x)).val) ∧
    (∀ b x, (g (susp (susp (theta 2).pt))).app ((L X).l₂ b x).val.val = ((L Y).l₂ _ (f.val.two.val b x)).val.val) ∧
    (∀ b x, (g (susp (susp (susp (theta 1).pt)))).app ((L X).l₃ b x).val.val.val = ((L Y).l₃ _ (f.val.three.val b x)).val.val.val) ∧
    ∀ b x, (g (susp (susp (susp (susp (theta 0).pt))))).app ((L X).l₄ b x).val.val.val.val = ((L Y).l₄ _ (f.val.four.val b x)).val.val.val.val
def Interval {C : Cat} {X Y : Pre C} (p q : Transform X Y) := ∃ H : ∀ x, Pasting.Homotopy (p.val x) (q.val x),
    ∀ {x y m} (f : C.hom x y) (t : (X.obj y).obj m) (u : Pasting.Arrow m 1), (H x).run ((X.act f).app t) u = (Y.act f).app ((H y).run t u)
end
end WeakUnits.Theta.Direct
/-! ## The nerve of a relative category -/
namespace WeakUnits.Geometry.Categories
open CategoryTheory
noncomputable section
universe u v w z
structure Object (C : Ordinary.Category.{u,v}) where
  val : C.Obj
instance (C : Ordinary.Category.{u,v}) : Category.{v} (Object C) where
  Hom X Y := C.Hom X.val Y.val
  id X := C.one X.val
  comp := C.mul
  id_comp := C.left
  comp_id := C.right
  assoc := C.assoc
variable {C : Ordinary.Category.{u,v}} {D : Ordinary.Category.{w,z}}
def functor (F : Ordinary.Fun C D) : Object C ⥤ Object D where
  obj a := ⟨F.obj a.val⟩
  map f := F.map f
  map_id a := F.one a.val
  map_comp f g := F.mul f g
abbrev Base (A : Ordinary.Relative.{u,v}) := Object A.toCategory
def weak (A : Ordinary.Relative.{u,v}) : MorphismProperty (Base A) := fun _ _ f => A.weak f
end
end WeakUnits.Geometry.Categories
/-! ## Invertible transformations between simplicial maps -/
namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L : SSet.{u}}
def interval : SSet.{u} where
  obj a := ULift.{u} (Fin (a.unop.len + 1) → Fin 2)
  map d := ↾fun t => ⟨t.down ∘ d.unop.toOrderHom⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro; rfl
def atBit (K : SSet.{u}) (i : Fin 2) : K ⟶ interval ⊗ K where
  app _ := ↾fun x => (⟨fun _ => i⟩,x)
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro; rfl
/-- Internal functor object. -/ abbrev diagrams (K L : SSet.{u}) := (ihom K).obj L
end
end WeakUnits.Geometry.SimplicialHo
/-! ## The full subcategory on diagrams that invert the marked arrows -/
namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed SimplicialHo
open scoped Simplicial
noncomputable section
universe u
variable {X Y T : SSet.{u}}
def edgeOf (a : X _⦋1⦌) : X.Edge (X.δ 1 a) (X.δ 0 a) := Edge.mk a rfl rfl
def IsoEdge (a : X _⦋1⦌) : Prop := IsIso (SSet.HomotopyCategory.homMk (edgeOf (X := X) a))
def vertices (Y X : SSet.{u}) : (Y ⟶ X) ≃ (diagrams Y X) _⦋0⦌ := curryHomEquiv'.trans (SSet.unitHomEquiv _)
def full {X : SSet.{u}} (P : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj a := { x | ∀ f : a ⟶ op ⦋0⦌, P (X.map f x) }
  map {a b} f x h := by
    intro g
    exact (congrArg P (ConcreteCategory.congr_hom (X.map_comp f g) x)).mp (h (f ≫ g))
namespace Marked
def Inverts (W : X _⦋1⦌ → Prop) (f : X ⟶ T) := ∀ e, W e → IsoEdge (X := T) (f.app _ e)
def selected (W : X _⦋1⦌ → Prop) (T : SSet.{u}) (z : (diagrams X T) _⦋0⦌) := Inverts W ((vertices X T).symm z)
abbrev inverting (W : X _⦋1⦌ → Prop) (T : SSet.{u}) : SSet.{u} := full (selected W T)
abbrev inclusion (W : X _⦋1⦌ → Prop) (T : SSet.{u}) : inverting W T ⟶ diagrams X T := (full (selected W T)).ι
end Marked
end
end WeakUnits.Geometry.Joyal
namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative)
abbrev original (C : Relative.{1,0}) := CategoryTheory.nerve (Base C)
end
end WeakUnits.Geometry.Localization
namespace WeakUnits.Geometry.DiagramCriterion
open CategoryTheory MonoidalClosed Categories
open scoped Simplicial
open Ordinary (Relative RelFun)
open SimplicialHo (diagrams)
open MonoidalCategory
open Joyal.Marked (Inverts inverting inclusion)
open WeakUnits.Geometry.Localization (original)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : SSet.{1}}
abbrev arrowsOf {A : Type 1} [Category.{0} A] (W : MorphismProperty A) (e : (CategoryTheory.nerve A) _⦋1⦌) : Prop := W e.hom
abbrev onNerve (F : RelFun C D) : original C ⟶ original D := CategoryTheory.nerveMap (functor F.toFun)
def AlongIso (f g : X ⟶ Y) : Prop := ∃ H : SimplicialHo.interval ⊗ X ⟶ Y, SimplicialHo.atBit X (Fin.last 0).castSucc ≫ H = f ∧
    SimplicialHo.atBit X (Fin.last 1) ≫ H = g
def TwoSided (p : X ⟶ Y) (q : Y ⟶ X) := AlongIso (𝟙 X) (p ≫ q) ∧ AlongIso (𝟙 Y) (q ≫ p)
def Presents (C : Relative.{1,0}) (i : original C ⟶ X) := X.Quasicategory ∧ Inverts (arrowsOf (weak C)) i ∧
    ∀ (T : SSet.{1}) [T.Quasicategory], ∃ (r : diagrams X T ⟶ inverting (arrowsOf (weak C)) T)
        (s : inverting (arrowsOf (weak C)) T ⟶ diagrams X T), r ≫ inclusion (arrowsOf (weak C)) T = (pre i).app T ∧ TwoSided r s
def Localizes (F : RelFun C D) (G : RelFun D C) := (∃ (K L : SSet.{1}) (i : original C ⟶ K) (j : original D ⟶ L) (p : K ⟶ L) (q : L ⟶ K),
    Presents C i ∧ Presents D j ∧ i ≫ p = onNerve F ≫ j ∧ j ≫ q = onNerve G ≫ i ∧ TwoSided p q) ∧
  ∀ {K L : SSet.{1}} {i : original C ⟶ K} {j : original D ⟶ L}, Presents C i → Presents D j →
    (∃ p, AlongIso (i ≫ p) (onNerve F ≫ j)) ∧ (∃ q, AlongIso (j ≫ q) (onNerve G ≫ i)) ∧
      ∀ {p q}, AlongIso (i ≫ p) (onNerve F ≫ j) → AlongIso (j ≫ q) (onNerve G ≫ i) → TwoSided p q
def OrdinaryModels (F : RelFun C D) (G : RelFun D C) : Prop := ∃ e : (weak C).Localization ≌ (weak D).Localization,
    Nonempty (functor F.toFun ⋙ (weak D).Q ≅ (weak C).Q ⋙ e.functor) ∧ Nonempty (functor G.toFun ⋙ (weak C).Q ≅ (weak D).Q ⋙ e.inverse)
open Cells.Algebraic (source)
open Theta.Direct (spaces)
open Ordinary (Change)
open Tamsamani (DetectsWeak)
/-- Theorems 1.1 and 1.2 and Lemma 13.1. One labelled realization with a relative section. -/
theorem theta_localization :
    ∃ (F : RelFun source (spaces 4)) (Q : RelFun (spaces 4) source),
      Theta.Direct.Labelled F ∧ DetectsWeak F ∧ DetectsWeak Q ∧
      Localizes F Q ∧ OrdinaryModels F Q ∧
      (∃ (a : ∀ X, (spaces 4).Hom (F.obj (Q.obj X)) X) (b : ∀ X, (spaces 4).Hom X (F.obj (Q.obj X))),
        (∀ X, (spaces 4).weak (a X) ∧ (spaces 4).weak (b X)) ∧
        (∀ X, Theta.Direct.Interval ((a X).thenMap (b X)) (Theta.Transform.id _) ∧
          Theta.Direct.Interval ((b X).thenMap (a X)) (Theta.Transform.id _)) ∧
        ∀ {X Y} (f : (spaces 4).Hom X Y),
          Theta.Direct.Interval ((F.map (Q.map f)).thenMap (a Y)) ((a X).thenMap f) ∧
          Theta.Direct.Interval (f.thenMap (b Y)) ((b X).thenMap (F.map (Q.map f)))) ∧
      ∃ (H : RelFun (spaces 4) (spaces 4)) (p : Change H (Q.follow F)) (q : Change H (.identity _)),
        (∀ X t, Pasting.TrivialFibration ((p.val X).val t)) ∧
          ∀ X t, Pasting.TrivialFibration ((q.val X).val t) := by
  sorry
open Opposite Theta Theta.Positive.Rect.Direct
variable {J : Theta.Cat} {P Q : Theta.Pre J → Prop}
/-- Forget a condition on objects, retaining every map. -/
def includeModels (h : ∀ X, P X → Q X) : RelFun (category P) (category Q) :=
  { obj := fun X => ⟨X.val,h _ X.property⟩, map := fun f => f,
    one := fun _ => rfl, mul := fun _ _ => rfl, weak := fun _ => id }
/-- Realization localizes onto the full subcategory cut out by the vertex condition. -/
def FullTarget (F : RelFun C D) (property : Base D → Prop) : Prop :=
  (∃ (Y : SSet.{1}) (j : original D ⟶ Y), Presents D j) ∧
  ∀ {Y : SSet.{1}} {j : original D ⟶ Y}, Presents D j →
    let v := fun x : Base D => j.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)
    let W := fun y : Y _⦋0⦌ => ∃ x, property x ∧
      Nonempty (SSet.HomotopyCategory.mk (X := Y) (v x) ≅ SSet.HomotopyCategory.mk (X := Y) y)
    (∀ x, W (v x) ↔ property x) ∧
      ∃! f : original C ⟶ (Joyal.full W : SSet.{1}),
        Presents C f ∧ f ≫ (Joyal.full W).ι = onNerve F ≫ j
/-- Theorem 1.2, including the ambient localization and its exact image. -/
theorem theta_full :
    ∃ (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source),
      Theta.Direct.Labelled F ∧ DetectsWeak F ∧ DetectsWeak G ∧ Localizes F G ∧ OrdinaryModels F G ∧
      (∀ X, Nonempty (Theta.Direct.GlobeLabels (G.obj X).val X.val)) ∧
      FullTarget (F.follow (includeModels (Q := fun X : Theta.Pre (theta 4) =>
        Theta.Direct.Segal X ∧ Theta.Direct.Axes 4 X) (fun _ h => ⟨h.1,h.2.1⟩)))
        (fun x => Theta.Direct.Top 4 x.val.val) := by
  sorry
end
end WeakUnits.Geometry.DiagramCriterion
