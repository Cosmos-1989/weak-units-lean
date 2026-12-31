module
public import Std

@[expose] public section
/-!
# Strict four-categories and complete four-fold Segal spaces

Theorems 1.1 and 1.2, expressed by comparison before localization.
The strict objects have unchosen weak units tested by translations.
The other side consists of diagrams on four copies of the simplex
category with the successive hom test for truncation. The comparison
on the strict side allows a different zigzag for each small diagram.
-/
namespace WeakUnits.Fibres
universe u v
variable {B : Type u} {X : B → Type v} {directions : Nat} {P : Fin directions → B → B → B → Prop}
/-- An operation at every allowed boundary, with no values required on unmatched inputs. -/
abbrev Ops (Y : B → Type v) (P : Fin directions → B → B → B → Prop) :=
  ∀ {i a b c}, P i a b c → Y a → Y b → Y c
/-- Associativity and interchange on every typed triple and rectangle, in execution order. -/
def Strict {Y : B → Type v} (m : Ops Y P) : Prop :=
  (∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f) (x : Y a) (y : Y b) (z : Y c),
    m dc (m ab x y) z = m ae x (m bc y z)) ∧
  (∀ {i j a b c d e f g h k}, i < j →
    ∀ (ab : P j a b e) (cd : P j c d f) (ef : P i e f k)
      (ac : P i a c g) (bd : P i b d h) (gh : P j g h k)
      (x : Y a) (y : Y b) (z : Y c) (w : Y d),
      m ef (m ab x y) (m cd z w) = m gh (m ac x z) (m bd y w))
end WeakUnits.Fibres
namespace WeakUnits.Cells
open WeakUnits.Fibres
universe u
/-- Products on boundaries, specified by their graph. Given just the
adjacent matches, the two evaluations must have a common output. -/
structure Signature (B : Type u) (d : Nat) (directions : Nat := 4) where
  P : Fin directions → B → B → B → Prop
  below : ∀ {i a b c}, P i a b c → i.val < d
  unique : ∀ {i a b c f}, P i a b c → P i a b f → c = f
  triple : ∀ {i a b c e f}, P i a b e → P i b c f →
    ∃ g, P i e c g ∧ P i a f g
  rect : ∀ {i j a b c d e f g h}, i < j → P j a b e → P j c d f →
    P i a c g → P i b d h → ∃ k, P i e f k ∧ P j g h k
variable {B : Type u} {d directions : Nat} {S : Signature B d directions}
/-- Cells over a prescribed boundary with all strict product laws. -/
structure Layer (S : Signature B d directions) where
  X : B → Type u
  op : Ops X S.P
  laws : Strict (P := S.P) (Y := X) op
/-- No products of objects are required in degree zero. -/
def initial (directions : Nat := 4) : Signature PUnit.{u+1} 0 directions where
  P _ _ _ _ := False
  below h := False.elim h
  unique h := False.elim h
  triple h := False.elim h
  rect _ h := False.elim h
/-- Each object lies over the unique empty boundary. -/
def objects (O : Type u) (directions : Nat := 4) : Layer (initial directions) where
  X _ := O
  op h := False.elim h
  laws := ⟨fun h => False.elim h,fun _ h => False.elim h⟩
namespace Layer
variable (A : Layer S)
/-- Two parallel d-cells. In dimension zero these are any two objects. -/
structure Ends where
  wall : B
  src : A.X wall
  tgt : A.X wall
/-- Boundary composition in the next dimension. -/
inductive Join : Fin directions → A.Ends → A.Ends → A.Ends → Prop
  | low {i a b c} (p : S.P i a b c) (x x' : A.X a) (y y' : A.X b) :
    Join i ⟨a,x,x'⟩ ⟨b,y,y'⟩ ⟨c,A.op p x y,A.op p x' y'⟩
  | top {i : Fin directions} (hi : i.val = d) {a} (x y z : A.X a) :
    Join i ⟨a,x,y⟩ ⟨a,y,z⟩ ⟨a,x,z⟩
/-- Every admissible direction lies below the next dimension. -/ theorem bound {i a b c} (p : A.Join i a b c) : i.val < d+1 := by
  cases p with
  | low p => exact Nat.lt_succ_of_lt (S.below p)
  | top h => exact Nat.lt_succ_of_le (Nat.le_of_eq h)
/-- Two composable boundaries have a unique composite boundary. -/ theorem unique {i a b c f} (p : A.Join i a b c) (q : A.Join i a b f) : c = f := by
  cases p with
  | low p =>
    cases q with
    | low q => cases S.unique p q; rfl
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
  | top h =>
    cases q with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => rfl
/-- A composable triple of boundaries admits both bracketings with the same result. -/ theorem triple {i a b c e f} (ab : A.Join i a b e) (bc : A.Join i b c f) :
    ∃ g, A.Join i e c g ∧ A.Join i a f g := by
  cases ab with
  | low p x x' y y' =>
    cases bc with
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
    | low q _ _ z z' =>
      obtain ⟨_,r,s⟩ := S.triple p q
      refine ⟨_, .low r _ _ _ _, ?_⟩
      have h := A.laws.1 p r q s x y z
      have h' := A.laws.1 p r q s x' y' z'
      dsimp only at h h'
      rw [h,h']
      exact .low s _ _ _ _
  | top h =>
    cases bc with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => exact ⟨_,.top h _ _ _,.top h _ _ _⟩
/-- Both compositions of a matching rectangle produce the same boundary. -/ theorem rect {i j a b c e f g h l} (ij : i < j) (ab : A.Join j a b f)
    (ce : A.Join j c e g) (ac : A.Join i a c h) (be : A.Join i b e l) :
    ∃ k, A.Join i f g k ∧ A.Join j h l k := by
  have lt : i.val < d := Nat.lt_of_lt_of_le ij (Nat.le_of_lt_succ (A.bound ab))
  cases ab with
  | low p x x' y y' =>
    cases ce with
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
    | low q z z' w w' =>
      cases ac with
      | top h => exact (Nat.ne_of_lt lt h).elim
      | low r =>
        cases be with
        | top h => exact (Nat.ne_of_lt lt h).elim
        | low s =>
          obtain ⟨_,t,u⟩ := S.rect ij p q r s
          refine ⟨_,.low t _ _ _ _,?_⟩
          have l := A.laws.2 ij p q t r s u x y z w
          have l' := A.laws.2 ij p q t r s u x' y' z' w'
          dsimp only at l l'
          rw [l,l']
          exact .low u _ _ _ _
  | top h =>
    cases ce with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top =>
      cases ac with
      | top s => exact (Nat.ne_of_lt lt s).elim
      | low r =>
        cases be with
        | top s => exact (Nat.ne_of_lt lt s).elim
        | low s =>
          cases S.unique r s
          exact ⟨_,.low r _ _ _ _,.top h _ _ _⟩
/-- The signature on parallel pairs, with the two boundary composition rules. -/
def next : Signature A.Ends (d+1) directions :=
  ⟨A.Join,A.bound,A.unique,A.triple,A.rect⟩
end Layer
/-- An extension in a single degree uses only products of like-dimensional
cells. A term has no nullary operation. -/
inductive Term (S : Signature B d directions) (G : B → Type u) : B → Type u
  | gen {a} (x : G a) : Term S G a
  | mul {i a b c} (p : S.P i a b c) : Term S G a → Term S G b → Term S G c
variable {G : B → Type u}
/-- Congruence generated by associativity and rectangular interchange. -/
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
      (p : S.P j a b e) (q : S.P j c d f) (r : S.P i e f k)
      (s : S.P i a c g) (t : S.P i b d h) (u : S.P j g h k)
      (x : Term S G a) (y : Term S G b) (z : Term S G c) (w : Term S G d) :
    Eqn (.mul r (.mul p x y) (.mul q z w)) (.mul u (.mul s x z) (.mul t y w))
/-- Equality of formal composites modulo the strict laws. -/ def laws (S : Signature B d directions) (G : B → Type u) (a : B) : Setoid (Term S G a) :=
  ⟨Eqn,⟨.same,.sym,.seq⟩⟩
/-- The product on equivalence classes of terms. -/ def node {i a b c} (p : S.P i a b c) :
    Quotient (laws S G a) → Quotient (laws S G b) → Quotient (laws S G c) :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (.mul p x y))
    (fun _ _ _ _ h k => Quotient.sound (Eqn.cong p h k))
/-- The free nonunital layer on generators at all prescribed boundaries. -/
def free (S : Signature B d directions) (G : B → Type u) : Layer S where
  X a := Quotient (laws S G a)
  op p := node p
  laws := by
    constructor
    · intro i a b c d e f p q r s x y z
      exact Quotient.inductionOn₃ x y z fun _ _ _ => Quotient.sound (Eqn.assoc p q r s _ _ _)
    · intro i j a b c d e f g h k ij p q r s t u x y z w
      induction w using Quotient.inductionOn with | _ w =>
      exact Quotient.inductionOn₃ x y z fun _ _ _ =>
        Quotient.sound (Eqn.exchange ij p q r s t u _ _ _ w)
/-- A map over the fixed lower skeleton. -/
def Preserves (Y Z : Layer S) (f : ∀ a, Y.X a → Z.X a) : Prop :=
  ∀ {i a b c} (p : S.P i a b c) (x : Y.X a) (y : Y.X b),
    f c (Y.op p x y) = Z.op p (f a x) (f b y)
end WeakUnits.Cells
namespace WeakUnits.Cells
open WeakUnits.Fibres
universe u
variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
/-- A map on boundaries preserving their products in every direction. -/
structure FaceMap (S : Signature B d directions) (T : Signature C d directions) where
  map : B → C
  joint : ∀ {i a b c}, S.P i a b c → T.P i (map a) (map b) (map c)
namespace FaceMap
variable (f : FaceMap S T)
/-- The identity map on boundaries. -/
def ident (S : Signature B d directions) : FaceMap S S := ⟨id, fun h => h⟩
/-- Restrict a layer to the indicated boundary labels. -/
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
/-- Four actual degrees with the empty boundary underneath the objects.
The higher boundary indices retain all iterated faces. -/
structure Four where
  O : Type u
  one : Layer (objects O).next
  two : Layer one.next
  three : Layer two.next
  four : Layer three.next
end WeakUnits.Cells
namespace WeakUnits.Cells
universe u
variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
/-- A family of binary relations on parallel cells. -/
abbrev Parallel (A : Layer S) := ∀ b, A.X b → A.X b → Prop
variable {X : Layer S} (Y : Layer X.next) (i : Fin directions) (h : i.val = d)
/-- Cells whose immediate faces are x and y. -/
abbrev Hom (Y : Layer X.next) {a} (x y : X.X a) := Y.X ⟨a,x,y⟩
/-- Top-direction product at a literal common face. -/
def times {a} {x y z : X.X a} : Hom Y x y → Hom Y y z → Hom Y x z :=
  Y.op (i := i) (Layer.Join.top h x y z)
/-- Identity action in both directions modulo a relation on parallel arrows. -/
def Acts (R : Parallel Y) {a} {x : X.X a} (e : Hom Y x x) : Prop :=
  (∀ (y : X.X a) (f : Hom Y x y), R _ (times Y i h e f) f) ∧
  (∀ (y : X.X a) (f : Hom Y y x), R _ (times Y i h f e) f)
/-- Existence of an identity class at every cell. -/
def HasUnits (R : Parallel Y) : Prop :=
  ∀ a (x : X.X a), ∃ e : Hom Y x x, Acts Y i h R e
/-- Isomorphism in the ordinary truncation, expressed on representatives. -/
def Adjacent (R : Parallel Y) : Parallel X :=
  fun _ x y => ∃ f : Hom Y x y, ∃ g : Hom Y y x,
    Acts Y i h R (times Y i h f g) ∧ Acts Y i h R (times Y i h g f)
namespace Four
variable (A : Four)
/-- Equality at the last level. -/
def equal4 : Parallel A.four := fun _ => Eq
/-- Two-way comparison by four-cells inverse up to equality. -/
def rel3 : Parallel A.three := Adjacent A.four 3 rfl A.equal4
/-- Comparison by three-cells with unit composites modulo rel3. -/
def rel2 : Parallel A.two := Adjacent A.three 2 rfl A.rel3
/-- Comparison by two-cells with unit composites modulo rel2. -/
def rel1 : Parallel A.one := Adjacent A.two 1 rfl A.rel2
end Four
/-- The nonunital composition functors carry pairs of inner identity
classes to identity classes. The two incoming boundaries need not agree. -/
def CompatibleUnits (Y : Layer X.next) (i : Fin directions) (h : i.val = d) (R : Parallel Y) : Prop :=
  ∀ {j a b c} (p : S.P j a b c) (x : X.X a) (y : X.X b)
    (e : Hom Y x x) (f : Hom Y y y), Acts Y i h R e → Acts Y i h R f →
      Acts Y i h R (x := X.op p x y) (Y.op (.low p x x y y) e f)
end WeakUnits.Cells
namespace WeakUnits.Cells
universe u
variable {B C E : Type u} {d directions : Nat} {S : Signature B d directions}
    {T : Signature C d directions} {U : Signature E d directions}
/-- Composition of changes of boundary. -/ def FaceMap.seq (f : FaceMap S T) (g : FaceMap T U) : FaceMap S U :=
  ⟨fun x => g.map (f.map x),fun h => g.joint (f.joint h)⟩
/-- Product preserving map in a single dimension. -/
structure Step (f : FaceMap S T) (X : Layer S) (Y : Layer T) where
  val : ∀ a, X.X a → Y.X (f.map a)
  mult : Preserves X (f.pull Y) val
namespace Step
variable {f : FaceMap S T} {g : FaceMap T U} {X : Layer S} {Y : Layer T} {Z : Layer U}
/-- The induced map on parallel pairs. -/ def next (p : Step f X Y) : FaceMap X.next Y.next where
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
/-- The identity map of a layer. -/ def ident (X : Layer S) : Step (FaceMap.ident S) X X := ⟨fun _ => id,fun _ _ _ => rfl⟩
/-- Compose layer maps and their boundary maps in order. -/ def seq (p : Step f X Y) (q : Step g Y Z) : Step (f.seq g) X Z where
  val a x := q.val _ (p.val a x)
  mult := by
    intro i a b c r x y
    exact (congrArg (q.val _) (p.mult r x y)).trans (q.mult (f.joint r) _ _)
end Step
/-- A function as a map in degree zero. -/ def onObjects (f : B → C) : Step (FaceMap.ident initial) (objects B) (objects C) :=
  ⟨fun _ => f,fun h => False.elim h⟩
/-- A map on objects and cells preserving every boundary and product. -/ structure StrictMap (A B : Four) where
  obj : A.O → B.O
  one : Step (onObjects obj).next A.one B.one
  two : Step one.next A.two B.two
  three : Step two.next A.three B.three
  four : Step three.next A.four B.four
namespace StrictMap
variable {A B C : Four.{u}}
/-- The identity strict functor. -/ def ident (A : Four) : StrictMap A A :=
  ⟨id,Step.ident _,Step.ident _,Step.ident _,Step.ident _⟩
/-- Strict functor composition in execution order. -/ def seq (p : StrictMap A B) (q : StrictMap B C) : StrictMap A C :=
  ⟨fun x => q.obj (p.obj x),p.one.seq q.one,p.two.seq q.two,
   p.three.seq q.three,p.four.seq q.four⟩
end StrictMap
end WeakUnits.Cells
namespace WeakUnits.Cells.StrictMap
universe u
/-- A pair of consecutive steps carries every two-sided identity action to
a two-sided identity action for the target relation. -/
def Keeps {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {b : FaceMap S T} {X : Layer S} {Y : Layer T}
    {U : Layer X.next} {V : Layer Y.next} (p : Step b X Y) (q : Step p.next U V)
    (i : Fin directions) (h : i.val = d) (R : Parallel U) (R' : Parallel V) : Prop :=
  ∀ a (x : X.X a) (e : Hom U x x), Acts U i h R e →
    Acts V i h R' (x := p.val a x) (q.val _ e)
variable {A B C : Four.{u}} {f : StrictMap A B} {g : StrictMap B C}
/-- Preservation of identity classes in all four degrees, defined even
when not all cells have units. -/
structure Unital (f : StrictMap A B) : Prop where
  one : Keeps (onObjects f.obj) f.one 0 rfl A.rel1 B.rel1
  two : Keeps f.one f.two 1 rfl A.rel2 B.rel2
  three : Keeps f.two f.three 2 rfl A.rel3 B.rel3
  four : Keeps f.three f.four 3 rfl A.equal4 B.equal4
/-- The identity functor passes each unit test. -/ theorem unital_id (A : Four) : Unital (ident A) :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
/-- Unit preservation is closed under composition. -/ theorem unital_seq (hf : Unital f) (hg : Unital g) : Unital (f.seq g) :=
  ⟨fun a x e h => hg.one _ _ _ (hf.one a x e h),
   fun a x e h => hg.two _ _ _ (hf.two a x e h),
   fun a x e h => hg.three _ _ _ (hf.three a x e h),
   fun a x e h => hg.four _ _ _ (hf.four a x e h)⟩
/-- A map preserves and reflects a relation and meets every target class.
This test does not presuppose that the relations are equivalences. -/
structure OnFibre {X Y : Type u} (p : X → Y) (R : X → X → Prop) (S : Y → Y → Prop) : Prop where
  detects : ∀ x y, R x y ↔ S (p x) (p y)
  onto : ∀ y, ∃ x, S (p x) y
/-- The object relation is isomorphism in the outer truncation when the
truncations exist. -/
def rel0 (A : Four) : A.O → A.O → Prop := Adjacent A.one ⟨0,Nat.zero_lt_succ 3⟩ rfl A.rel1 PUnit.unit
/-- Comparison at every prescribed boundary, including the empty boundary
of objects. At the top, comparison modulo equality is literal bijectivity. -/
structure Weak (f : StrictMap A B) : Prop where
  obj : OnFibre f.obj (rel0 A) (rel0 B)
  one : ∀ a, OnFibre (f.one.val a) (A.rel1 a) (B.rel1 _)
  two : ∀ a, OnFibre (f.two.val a) (A.rel2 a) (B.rel2 _)
  three : ∀ a, OnFibre (f.three.val a) (A.rel3 a) (B.rel3 _)
  four : ∀ a, Function.Injective (f.four.val a) ∧ Function.Surjective (f.four.val a)
end WeakUnits.Cells.StrictMap
namespace WeakUnits.Cells.Native
variable {B C : Type} {d directions : Nat} {S : Signature B d directions}
    {i : Fin directions} {a b c : B} {A : Layer S}
/-- The boundary with the stated source and target. -/ abbrev bd (u v : A.X a) : A.Ends := ⟨a,u,v⟩
/-- A pair of boundary products in a lower direction. -/ abbrev low (p : S.P i a b c) (r s : A.X a) (t u : A.X b) :
    A.next.P i (bd r s) (bd t u) (bd (A.op p r t) (A.op p s u)) :=
  Layer.Join.low p r s t u
/-- Concatenation at the top available direction. -/ abbrev high (h : d < directions) (p q r : A.X a) :
    A.next.P ⟨d,h⟩ (bd p q) (bd q r) (bd p r) :=
  Layer.Join.top (A := A) (i := ⟨d,h⟩) rfl p q r
namespace Slice
/-- A fixed boundary with no lower products. -/ def signature (d : Nat) : Signature Unit d directions where
  P _ _ _ _ := False
  below h := False.elim h
  unique h := False.elim h
  triple h := False.elim h
  rect _ h := False.elim h
/-- Select one fibre by its boundary. -/ def atWall (S : Signature B d directions) (a : B) : FaceMap (signature (directions := directions) d) S :=
  ⟨fun _ => a,fun h => False.elim h⟩
end Slice
end WeakUnits.Cells.Native
variable {width : Nat}
namespace WeakUnits.Cells.Native.Labels
variable {B C : Type} {d : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B} {b : C} {A : Layer S} {A' : Layer T}
namespace OneMap
variable {L : Layer A.next} {K : Layer A'.next}
/-- Essential surjectivity and a bijection on each hom set. -/ def DK (h : d < width) (u : A.X a → A'.X b)
    (v : ∀ x y, Cells.Hom L x y → Cells.Hom K (u x) (u y)) : Prop :=
  (∀ y, ∃ x, Adjacent K ⟨d,h⟩ rfl (fun _ => Eq) b (u x) y) ∧
  ∀ x y, Function.Injective (v x y) ∧ Function.Surjective (v x y)
end OneMap
namespace Arrays.PointModel
/- J has one object. Its intermediate layers are freely generated by
one cell per boundary. At the top there is a single cell over each pair. -/
/-- A single cell over each possible boundary. -/ def indiscrete (S : Signature B d width) : Layer S where
  X _ := Unit
  op _ _ _ := ()
  laws := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
/-- The one-object layer at depth d. -/ abbrev vertex (d : Nat) (width : Nat := 4) := indiscrete (Slice.signature (directions := width) d)
/-- Freely add one generator over each pair of parallel cells. -/ abbrev level (A : Layer S) := free A.next (fun _ => Unit)
/-- The point at a specified cell. -/ def selectObj (x : A.X a) : Step (Slice.atWall S a) (vertex d width) A where
  val _ _ := x
  mult p := False.elim p
/-- The free arrows at the sole object of the walking point. -/ abbrev Words (d : Nat) (width : Nat := 4) := level (vertex d width)
/-- Freely generated faces between the arrows of the walking point. -/ abbrev Faces (d : Nat) (width : Nat := 4) := level (Words d width)
end Arrays.PointModel

/-! ## Translation by a point resolution in one to three dimensions -/
namespace Binary
open Arrays.PointModel (indiscrete level)
variable {f : FaceMap T S} {i : Fin width} {z : B} {p : Step f A' A}
    {K : Layer A.next} {Y : Layer K.next} {l : d+1 < width}
    {q : Step p.next (Arrays.PointModel.level A') K}
    {Z : Layer Y.next} {o : d+2 < width}
    {s : Step q.next (Arrays.PointModel.level (Arrays.PointModel.level A')) Y}
/-- A bijection of sets. -/ def Bij {X Y : Type} (f : X → Y) := Function.Injective f ∧ Function.Surjective f
/-- The one-dimensional DK test for multiplication by a selector on the right. -/ def right1 (h : d < width) (j : S.P i a (f.map b) z)
    (m : Step p.next (indiscrete A'.next) K) : Prop :=
  (∀ t, ∃ x y, Adjacent K ⟨d,h⟩ rfl (fun _ => Eq) z (A.op j x (p.val b y)) t) ∧
  ∀ (x x' : A.X a) (y y' : A'.X b), Bij (fun u : Cells.Hom K x x' =>
    K.op (low j x x' (p.val b y) (p.val b y')) u (m.val (bd y y') ()))
/-- The one-dimensional DK test for multiplication by a selector on the left. -/ def left1 (h : d < width) (j : S.P i (f.map b) a z)
    (m : Step p.next (indiscrete A'.next) K) : Prop :=
  (∀ t, ∃ y x, Adjacent K ⟨d,h⟩ rfl (fun _ => Eq) z (A.op j (p.val b y) x) t) ∧
  ∀ (y y' : A'.X b) (x x' : A.X a), Bij (fun u : Cells.Hom K x x' =>
    K.op (low j (p.val b y) (p.val b y') x x') (m.val (bd y y') ()) u)
/-- Equivalence by inverse arrows up to invertible two-cells. -/ def adjacent2 (K : Layer A.next) (Y : Layer K.next) (h : d < width) (l : d+1 < width) :=
  Adjacent K ⟨d,h⟩ rfl (Adjacent Y ⟨d+1,l⟩ rfl (fun _ => Eq))
/-- Essential surjectivity and the one-dimensional hom test for the right action. -/ def right2 (h : d < width) (l : d+1 < width) (j : S.P i a (f.map b) z)
    (m : Step q.next (indiscrete (level A').next) Y) : Prop :=
  (∀ t, ∃ x y, adjacent2 K Y h l z (A.op j x (p.val b y)) t) ∧
  ∀ (x x' : A.X a) (y y' : A'.X b),
    right1 l (b := bd y y') (low j x x' (p.val b y) (p.val b y')) m
/-- Essential surjectivity and the one-dimensional hom test for the left action. -/ def left2 (h : d < width) (l : d+1 < width) (j : S.P i (f.map b) a z)
    (m : Step q.next (indiscrete (level A').next) Y) : Prop :=
  (∀ t, ∃ y x, adjacent2 K Y h l z (A.op j (p.val b y) x) t) ∧
  ∀ (y y' : A'.X b) (x x' : A.X a),
    left1 l (b := bd y y') (low j (p.val b y) (p.val b y') x x') m
/-- Equivalence by inverse arrows up to equivalence in two-dimensional homs. -/ def adjacent3 (K : Layer A.next) (Y : Layer K.next) (Z : Layer Y.next)
    (h : d < width) (l : d+1 < width) (o : d+2 < width) :=
  Adjacent K ⟨d,h⟩ rfl (adjacent2 Y Z l o)
/-- Essential surjectivity and the two-dimensional hom test for the right action. -/ def right3 (h : d < width) (l : d+1 < width) (o : d+2 < width) (j : S.P i a (f.map b) z)
    (m : Step s.next (indiscrete (level (level A')).next) Z) : Prop :=
  (∀ t, ∃ x y, adjacent3 K Y Z h l o z (A.op j x (p.val b y)) t) ∧
  ∀ (x x' : A.X a) (y y' : A'.X b),
    right2 l o (b := bd y y') (low j x x' (p.val b y) (p.val b y')) m
/-- Essential surjectivity and the two-dimensional hom test for the left action. -/ def left3 (h : d < width) (l : d+1 < width) (o : d+2 < width) (j : S.P i (f.map b) a z)
    (m : Step s.next (indiscrete (level (level A')).next) Z) : Prop :=
  (∀ t, ∃ y x, adjacent3 K Y Z h l o z (A.op j (p.val b y) x) t) ∧
  ∀ (y y' : A'.X b) (x x' : A.X a),
    left2 l o (b := bd y y') (low j (p.val b y) (p.val b y') x x') m
end Binary
end WeakUnits.Cells.Native.Labels
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
variable {B : Type} {d : Nat} {S : Signature B d width} {A : Layer S} {a : B}
    {L : Layer A.next} {K : Layer L.next}
/-- A strict selector from the walking two-dimensional point, preserving weak units. -/ structure Choice2 (h : d < width) (j : d+1 < width) (x : A.X a) (K : Layer L.next) where
  arrows : Step (selectObj x).next (Words d width) L
  cells : Step arrows.next (indiscrete (Words d width).next) K
  units : ∀ b (t : (Words d width).X b), Acts L ⟨d,h⟩ rfl
    (Adjacent K ⟨d+1,j⟩ rfl (fun _ => Eq)) (a := a) (x := x) (arrows.val b t)
  loops : ∀ b (t : (Words d width).X b), Acts K ⟨d+1,j⟩ rfl (fun _ => Eq)
    (a := bd x x) (x := arrows.val b t) (cells.val (bd t t) ())
/-- A strict selector from the walking three-dimensional point, preserving weak units. -/ structure Choice3 (h : d < width) (j : d+1 < width) (l : d+2 < width) (x : A.X a) (Y : Layer K.next) where
  arrows : Step (selectObj x).next (Words d width) L
  faces : Step arrows.next (Faces d width) K
  cells : Step faces.next (indiscrete (Faces d width).next) Y
  units : ∀ b (t : (Words d width).X b), Acts L ⟨d,h⟩ rfl (Binary.adjacent2 K Y j l)
    (a := a) (x := x) (arrows.val b t)
  loops : ∀ b (t : (Words d width).X b) (q : Cells.Hom (Faces d width) t t), Acts K ⟨d+1,j⟩ rfl
    (Adjacent Y ⟨d+2,l⟩ rfl (fun _ => Eq)) (a := bd x x) (x := arrows.val b t) (faces.val (bd t t) q)
  top : ∀ b (q : (Faces d width).X b), Acts Y ⟨d+2,l⟩ rfl (fun _ => Eq)
    (a := arrows.next.map b) (x := faces.val b q) (cells.val (bd q q) ())
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
namespace WeakUnits.Cells.Native.Labels
variable {B : Type} {d : Nat} {S : Signature B d width} {a : B} {A : Layer S}
namespace Arrays
variable {h : d < width} {x y : A.X a} {L : Layer A.next} {K : Layer L.next}
    {Y : Layer K.next} {Z : Layer Y.next}
open PointModel
namespace AtOne
open OneMap
/-- Compose an outgoing arrow after the candidate unit. -/ def leftObj {h : d < width} (p : Cells.Hom L x x) (q : Cells.Hom L x y) := Cells.times L ⟨d,h⟩ rfl p q
/-- Compose the candidate unit after an incoming arrow. -/ def rightObj {h : d < width} (p : Cells.Hom L x x) (q : Cells.Hom L y x) := Cells.times L ⟨d,h⟩ rfl q p
/-- Left multiplication on hom arrows using the chosen endomorphism. -/ def leftArr {p : Cells.Hom L x x} (r : Cells.Hom K p p) (q t : Cells.Hom L x y)
    (v : Cells.Hom K q t) : Cells.Hom K (leftObj (h := h) p q) (leftObj (h := h) p t) :=
  K.op (low (high h x x y) p p q t) r v
/-- Right multiplication on hom arrows using the chosen endomorphism. -/ def rightArr {p : Cells.Hom L x x} (r : Cells.Hom K p p) (q t : Cells.Hom L y x)
    (v : Cells.Hom K q t) : Cells.Hom K (rightObj (h := h) p q) (rightObj (h := h) p t) :=
  K.op (low (high h y x x) q t p p) v r
/-- Idempotence up to isomorphism and both translation equivalences on one-dimensional homs. -/ def Algebraic (h : d < width) (j : d+1 < width) (p : Cells.Hom L x x) (e : Cells.Hom K p p) : Prop :=
  Adjacent K ⟨d+1,j⟩ rfl (fun _ => Eq) (bd x x) (Cells.times L ⟨d,h⟩ rfl p p) p ∧
  (∀ y : A.X a, DK (L := K) (K := K) j (leftObj (h := h) (y := y) p) (leftArr (h := h) e)) ∧
  ∀ y : A.X a, DK (L := K) (K := K) j (rightObj (h := h) (y := y) p) (rightArr (h := h) e)
/-- Each object has a candidate with a strict unit on it passing both translation tests. -/ def Test (h : d < width) (j : d+1 < width) (K : Layer L.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ e : Cells.Hom K p p,
    Acts K ⟨d+1,j⟩ rfl (fun _ => Eq) e ∧ Algebraic h j p e
end AtOne
namespace AtTwo
/-- Idempotence up to equivalence and both actions of a two-dimensional selector are DK. -/ def Algebraic (h : d < width) (j : d+1 < width) (l : d+2 < width) (p : Cells.Hom L x x)
    (r : Choice2 j l p Y) : Prop :=
  Binary.adjacent2 K Y j l (bd x x) (L.op (high h x x x) p p) p ∧
    (∀ y : A.X a, Binary.left2 j l (b := ()) (high h x x y) r.cells) ∧
    ∀ y : A.X a, Binary.right2 j l (b := ()) (high h y x x) r.cells
/-- Existence at each object of a candidate unit with a passing two-dimensional selector. -/ def Test (h : d < width) (j : d+1 < width) (l : d+2 < width) (Y : Layer K.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ t : Choice2 j l p Y, Algebraic h j l p t
end AtTwo
namespace AtThree
/-- Idempotence up to equivalence and both actions of a three-dimensional selector are DK. -/ def Algebraic (h : d < width) (j : d+1 < width) (l : d+2 < width) (o : d+3 < width) (p : Cells.Hom L x x)
    (r : Choice3 j l o p Z) : Prop :=
  Binary.adjacent3 K Y Z j l o (bd x x) (L.op (high h x x x) p p) p ∧
    (∀ y : A.X a, Binary.left3 j l o (b := ()) (high h x x y) r.cells) ∧
    ∀ y : A.X a, Binary.right3 j l o (b := ()) (high h y x x) r.cells
/-- Existence at each object of a candidate unit with a passing three-dimensional selector. -/ def Test (h : d < width) (j : d+1 < width) (l : d+2 < width) (o : d+3 < width) (Z : Layer Y.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ t : Choice3 j l o p Z, Algebraic h j l o p t
end AtThree
end Arrays
end WeakUnits.Cells.Native.Labels
namespace WeakUnits.Cells.Native.FourNerve
open Labels.Arrays
/-- All four predicates involve only compositions, relations on parallel
cells and the free resolutions of a point. The selectors occur under
existential quantifiers and are never extra structure on an object. -/
structure Intrinsic (U : Four.{0}) : Prop where
  inFour : CompatibleUnits U.four 3 rfl U.equal4
  inThree : CompatibleUnits U.three 2 rfl U.rel3
  inTwo : CompatibleUnits U.two 1 rfl U.rel2
  top : HasUnits U.four 3 rfl U.equal4
  thirdTest : AtOne.Test (by decide) (by decide) U.four
  secondTest : AtTwo.Test (by decide) (by decide) (by decide) U.four
  firstTest : AtThree.Test (by decide) (by decide) (by decide) (by decide) U.four
/-- Invariance under surjective strict covers with bijective top fibres. -/
theorem intrinsic_cover {A B : Four.{0}} (f : StrictMap A B)
    (h : Function.Surjective f.obj) (p : ∀ w, Function.Surjective (f.one.val w))
    (q : ∀ w, Function.Surjective (f.two.val w)) (r : ∀ w, Function.Surjective (f.three.val w))
    (s : ∀ w, Function.Injective (f.four.val w) ∧ Function.Surjective (f.four.val w)) :
    (Intrinsic A ↔ Intrinsic B) ∧ StrictMap.Unital f ∧ (Intrinsic B → StrictMap.Weak f) := by sorry
end WeakUnits.Cells.Native.FourNerve
/-! ## Relative categories and zigzags over a fixed index -/
namespace WeakUnits.Ordinary
universe u v w z
/-- An ordinary category with products of arrows written in execution order. -/ structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ a, Hom a a
  mul : ∀ {a b c}, Hom a b → Hom b c → Hom a c
  left : ∀ {a b} (f : Hom a b), mul (one a) f = f
  right : ∀ {a b} (f : Hom a b), mul f (one b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    mul (mul f g) h = mul f (mul g h)
/-- An ordinary functor preserving identities and composition. -/ structure Fun (C : Category.{u,v}) (D : Category.{w,z}) where
  obj : C.Obj → D.Obj
  map : ∀ {a b}, C.Hom a b → D.Hom (obj a) (obj b)
  one : ∀ a, map (C.one a) = D.one (obj a)
  mul : ∀ {a b c} (f : C.Hom a b) (g : C.Hom b c),
    map (C.mul f g) = D.mul (map f) (map g)
/-- A category with marked arrows. Saturation is unnecessary here. -/
structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop
/-- A functor preserving the arrows to invert. -/ structure RelFun (C : Relative.{u,v}) (D : Relative.{w,z})
    extends Fun C.toCategory D.toCategory where
  weak : ∀ {a b} (f : C.Hom a b), C.weak f → D.weak (map f)
end WeakUnits.Ordinary
namespace WeakUnits.Ordinary
universe u v w z
variable {C : Relative.{u,v}} {D : Relative.{w,z}}
/-- The identity relative functor. -/ def RelFun.identity (C : Relative) : RelFun C C where
  obj := id
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ w := w
/-- Composition of relative functors in execution order. -/ def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  one x := by rw [F.one,G.one]
  mul f g := by rw [F.mul,G.mul]
  weak f h := G.weak _ (F.weak f h)
end WeakUnits.Ordinary
namespace WeakUnits.Ordinary
universe u v w z
variable {C D E : Relative.{1,0}} {I : Relative.{u,v}}
noncomputable section
/-- A strict natural transformation, objectwise a weak equivalence. -/
structure Change (u v : RelFun I C) where
  val : ∀ x, C.Hom (u.obj x) (v.obj x)
  weak : ∀ x, C.weak (val x)
  natural : ∀ {x y} (f : I.Hom x y), C.mul (u.map f) (val y) = C.mul (val x) (v.map f)
/-- A zigzag through relative diagrams over the very same index. -/
inductive Zigzag : RelFun I C → RelFun I C → Prop
  | step {u v} : Change u v → Zigzag u v
  | refl (u) : Zigzag u u
  | rev {u v} : Zigzag u v → Zigzag v u
  | join {u v w} : Zigzag u v → Zigzag v w → Zigzag u w
/-- Every small relative diagram is joined to its image by a zigzag. -/ def OnDiagrams (F : RelFun C C) : Prop :=
  ∀ (I : Relative.{0,0}) (u : RelFun I C), Zigzag u (u.follow F)
/-- The right zigzag is global. On the left each small diagram
has its own zigzag. Neither side requires a chosen system of units. -/
def DiagramInverses (F : RelFun C D) (G : RelFun D C) : Prop :=
  OnDiagrams (F.follow G) ∧ Zigzag (.identity D) (G.follow F)
end
end WeakUnits.Ordinary
namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative)
open Native.FourNerve
open StrictMap
/-- The relative category of strict four-categories passing the intrinsic unit tests, with unit-preserving functors and DK equivalences. -/ def source : Relative.{1,0} where
  Obj := {A : Four.{0} // Intrinsic A}
  Hom A B := {f : StrictMap A.val B.val // Unital f}
  one A := ⟨ident A.val,unital_id _⟩
  mul f g := ⟨f.val.seq g.val,unital_seq f.property g.property⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := Weak f.val
end WeakUnits.Cells.Algebraic
/-! ## Simplicial sets and the cylinder test -/
namespace WeakUnits.Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/ structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
/-- The identity on a finite ordinal. -/ def ident (m : Nat) : Arrow m m where
  atV i _ := i
  bound _ hi := hi
  mono _ _ _ _ h := h
/-- The composite of two ordinal maps. -/ def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k where
  atV i h := g.atV _ (f.bound i h)
  bound i h := g.bound _ (f.bound i h)
  mono i j hi hj h := g.mono _ _ _ _ (f.mono i j hi hj h)
end Arrow
/-- A simplicial set in ordinal coordinates. -/ structure Simp where
  obj : Nat → Type
  act : ∀ {k m}, Arrow k m → obj m → obj k
  ident : ∀ {m} (x : obj m), act (Arrow.ident m) x = x
  comp : ∀ {k m n} (f : Arrow k m) (g : Arrow m n) (x : obj n),
    act f (act g x) = act (f.comp g) x
/-- A simplicial map. -/ structure Map (X Y : Simp) where
  app : ∀ {m}, X.obj m → Y.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m), app (X.act f x) = Y.act f (app x)
/-- A collection of simplices closed under all simplicial operators. -/ structure Sub (X : Simp) where
  has : ∀ {m}, X.obj m → Prop
  stable : ∀ {k m} (f : Arrow k m) {x : X.obj m}, has x → has (X.act f x)
variable {X Y : Simp} {A B C : Sub X}
/-- Inclusion of simplicial subsets. -/ def Below (A B : Sub X) : Prop := ∀ {m} (x : X.obj m), A.has x → B.has x
/-- A simplicial map defined on a specified subset. -/ structure PartialMap (A : Sub X) (Z : Simp) where
  val : ∀ {m} (x : X.obj m), A.has x → Z.obj m
  natural : ∀ {k m} (f : Arrow k m) (x : X.obj m) (h : A.has x),
    val (X.act f x) (A.stable f h) = Z.act f (val x h)
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
/-- Restrict to the smaller simplicial subset. -/ def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K where
  val x a := f.val x (h x a)
  natural b x hx := f.natural b x (h x hx)
/-- Postcompose a simplicial map. -/ def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K where
  app x := g.app (f.app x)
  natural b x := by rw [f.natural, g.natural]
/-- The identity simplicial map. -/ def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
/-- A constant simplex of the interval. -/ def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 where
  atV _ _ := i
  bound _ _ := Nat.le_of_lt_succ i.isLt
  mono _ _ _ _ _ := Nat.le_refl _
open Cylinder (const)
/-- A simplicial homotopy from a to b parametrized by Δ[1]. -/ structure Homotopy (a b : Map X Y) where
  run : ∀ {n}, X.obj n → Arrow n 1 → Y.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t,
    run (X.act u x) (u.comp t) = Y.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = a.app x
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = b.app x
/-- The equivalence relation generated by simplicial homotopies. -/ inductive Homotopic : Map X Y → Map X Y → Prop where
  | step {a b : Map X Y} : Homotopy a b → Homotopic a b
  | symm {a b : Map X Y} : Homotopic a b → Homotopic b a
  | trans {a b c : Map X Y} : Homotopic a b → Homotopic b c → Homotopic a c
/-- Existence of a two-sided inverse up to chains of homotopies. -/ def HEquiv (a : Map X Y) := ∃ g : Map Y X,
  Homotopic (a.thenMap g) (identity X) ∧ Homotopic (g.thenMap a) (identity Y)
/-- Equality of ordinal maps is determined by their vertex values. -/ theorem Arrow.ext {m n} {f g : Arrow m n} (e : ∀ i h, f.atV i h = g.atV i h) : f = g := by
  cases f
  cases g
  dsimp at e
  cases funext fun i => funext (e i)
  rfl
/-- The map selecting one vertex of an ordinal. -/ def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩
/-- The constant simplicial set on D. -/ def discrete (D : Type) : Simp where
  obj _ := D
  act _ := id
  ident _ := rfl
  comp _ _ _ := rfl
/-- The representable simplicial set Δ[n]. -/ def simplex (n : Nat) : Simp where
  obj m := Arrow m n
  act f g := f.comp g
  ident _ := rfl
  comp _ _ _ := rfl
end WeakUnits.Pasting
namespace WeakUnits.Theta
open WeakUnits.Pasting
/-- A small category of shapes with a chosen terminal point. -/ structure Cat where
  Obj : Type
  hom : Obj → Obj → Type
  unit : ∀ x, hom x x
  mul : ∀ {x y z}, hom x y → hom y z → hom x z
  left : ∀ {x y} (f : hom x y), mul (unit x) f = f
  right : ∀ {x y} (f : hom x y), mul f (unit y) = f
  assoc : ∀ {x y z t} (f : hom x y) (g : hom y z) (h : hom z t),
    mul (mul f g) h = mul f (mul g h)
  pt : Obj
  last : ∀ x, hom x pt
  unique : ∀ {x} (f : hom x pt), f = last x
/-- A contravariant diagram of simplicial sets on the category of shapes. -/ structure Pre (C : Cat) where
  obj : C.Obj → Simp
  act : ∀ {x y}, C.hom x y → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (t : (obj z).obj n),
    (act f).app ((act g).app t) = (act (C.mul f g)).app t
variable {C : Cat}
/-- A natural transformation of simplicial presheaves. -/ structure Transform (F G : Pre C) where
  val : ∀ x, Map (F.obj x) (G.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (t : (F.obj y).obj n),
    (val x).app ((F.act f).app t) = (G.act f).app ((val y).app t)
/-- Cartesian product of simplicial sets. -/ def times (K L : Simp) : Simp where
  obj n := K.obj n × L.obj n
  act u t := (K.act u t.1,L.act u t.2)
  ident t := Prod.ext (K.ident t.1) (L.ident t.2)
  comp u v t := Prod.ext (K.comp u v t.1) (L.comp u v t.2)
/-- The identity transformation of a presheaf. -/ def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
/-- Composition of presheaf maps. -/ def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) :
    Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)
/-- Extension against all objectwise monomorphisms satisfying an
additional test P, such as objectwise weak equivalence. -/
def InjectiveFor (P : ∀ {K L : Simp}, Map K L → Prop) (X : Pre C) : Prop :=
  ∀ {F G : Pre C} (a : Transform F G),
    (∀ y n, Function.Injective (@Map.app _ _ (a.val y) n)) →
    (∀ y, P (a.val y)) → ∀ b : Transform F X, ∃ c : Transform G X, a.thenMap c = b
end WeakUnits.Theta
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z A B : Simp} {U V : Sub K} {n : Nat}
namespace Track
/-- The simplicial cylinder on K. -/ abbrev slab (K : Simp) := times K (simplex 1)
/-- The cylinder on the subobject inside the whole cylinder. -/ def line (U : Sub K) : Sub (slab K) where
  has t := U.has t.1
  stable u _ h := U.stable u h
/-- Restrict a homotopy to one end of the cylinder. -/ def along (p : PartialMap (line U) X) (i : Fin 2) : PartialMap U X :=
  ⟨fun x h => p.val (x,const i _) h,fun u x h => p.natural u (x,const i _) h⟩
/-- Taking cylinders preserves inclusions. -/ theorem mono (u : Below U V) : Below (line U) (line V) := fun t h => u t.1 h
end Track
open Track
namespace PathObject
/-- Extend a homotopy from U to V while fixing a specified end on V. -/ def ExtendAt (X : Simp) (i : Fin 2) (u : Below U V) :=
  ∀ (a : PartialMap (line U) X) (b : PartialMap V X), along a i = b.restr u →
    ∃ d : PartialMap (line V) X, d.restr (mono u) = a ∧ along d i = b
end PathObject
open PathObject
/-- The simplicial mapping space with n-simplices the maps out of X × Δ[n]. -/ def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl
namespace Functions
/-- Precompose by a and postcompose by b on mapping spaces. -/ def change (a : Map X Y) (b : Map A B) : Map (functions Y A) (functions X B) where
  app t :=
    { app := fun x => b.app (t.app (a.app x.1,x.2))
      natural := fun u x =>
        (congrArg (fun y => b.app (t.app (y,u.comp x.2))) (a.natural u x.1)).trans
          ((congrArg b.app (t.natural u (a.app x.1,x.2))).trans (b.natural u _)) }
  natural _ _ := rfl
/-- Restriction of a mapping space along the domain map. -/ def pre (a : Map X Y) (A) := change a (identity A)
end Functions
/-- Homotopy extension from either end of a cylinder, for all inclusions. -/
def CylinderKan (X : Simp) : Prop :=
  ∀ {K : Simp} {U V : Sub K} (i : Fin 2) (u : Below U V), ExtendAt X i u
/-- Weak equivalences are detected by mapping into Kan complexes. -/
def WeakMap (f : Map X Y) : Prop :=
  ∀ {K}, CylinderKan K → HEquiv (Functions.pre f K)
/-- A path of vertices, allowing either orientation. -/
inductive ConnectedBy (X : Simp) : X.obj 0 → X.obj 0 → Prop
  | edge (z : X.obj 1) : ConnectedBy X (X.act (Cylinder.const 0 0) z) (X.act (Cylinder.const 1 0) z)
  | rev {x y} : ConnectedBy X x y → ConnectedBy X y x
  | join {x y z} : ConnectedBy X x y → ConnectedBy X y z → ConnectedBy X x z
/-- The image meets the component of the given vertex. -/ def Meets (d : Map X Y) (y : Y.obj 0) : Prop := ∃ x, ConnectedBy Y (d.app x) y
/-- Every family whose vertices lie in identity components is homotopic
to the family of identities at its sources. -/
def IdentityFamilies (d : Map X Y) (r : Map Y X) : Prop :=
  ∀ {Z : Simp} (g : Map Z Y), (∀ z : Z.obj 0, Meets d (g.app z)) →
    Homotopic ((g.thenMap r).thenMap d) g
/-! ## Strings, indexing categories and rectangular presheaves -/
variable {r : Nat}
/-- Vertex and edge spaces of a string with the two incidence maps for each edge. -/ structure StringDiagram (r : Nat) where
  points : Simp
  edge : Fin r → Simp
  src : ∀ i, Map (edge i) points
  dst : ∀ i, Map (edge i) points
namespace StringDiagram
variable {P Q R : StringDiagram r}
/-- An n-simplex in the space of composable strings, including its vertices. -/ structure Entry (P : StringDiagram r) (n : Nat) where
  vertex : Fin (r+1) → P.points.obj n
  column : ∀ i, (P.edge i).obj n
  left : ∀ i, (P.src i).app (column i) = vertex i.castSucc
  right : ∀ i, (P.dst i).app (column i) = vertex i.succ
/-- A compatible string is determined by its vertices and edges. -/ theorem Entry.ext {a b : Entry P n} (h : ∀ i, a.vertex i = b.vertex i)
    (k : ∀ i, a.column i = b.column i) : a = b := by
  cases a
  cases b
  cases funext h
  cases funext k
  rfl
/-- The simplicial limit of the incidence diagram. -/ def strings (P : StringDiagram r) : Simp where
  obj := P.Entry
  act u t :=
    { vertex i := P.points.act u (t.vertex i)
      column i := (P.edge i).act u (t.column i)
      left i := ((P.src i).natural u _).trans (congrArg (P.points.act u) (t.left i))
      right i := ((P.dst i).natural u _).trans (congrArg (P.points.act u) (t.right i)) }
  ident _ := Entry.ext (fun _ => P.points.ident _) (fun i => (P.edge i).ident _)
  comp u v _ := Entry.ext (fun _ => P.points.comp u v _) (fun i => (P.edge i).comp u v _)
end StringDiagram
end WeakUnits.Pasting
namespace WeakUnits.Pasting.Graph
variable {m : Nat}
/-- The unique map to the ordinal [0]. -/ def collapse (m : Nat) : Arrow m 0 where
  atV _ _ := 0
  bound _ _ := Nat.le_refl _
  mono _ _ _ _ _ := Nat.le_refl _
end WeakUnits.Pasting.Graph
namespace WeakUnits.Theta
open Pasting (Arrow)
variable {n : Nat}
namespace Strings
/-- The ordinal map with prescribed initial and final vertices. -/ def endpoints (i j : Nat) (h : i ≤ j) (k : j ≤ n) : Arrow 1 n where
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
/-- The terminal category Θ₀. -/ def base : Cat where
  Obj := Unit
  hom _ _ := Unit
  unit _ := ()
  mul _ _ := ()
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  pt := ()
  last _ := ()
  unique _ := rfl
namespace Positive.Rect
/-- The product of the simplex category and C. -/ def delta (C : Cat) : Cat where
  Obj := Nat × C.Obj
  hom x y := Arrow x.1 y.1 × C.hom x.2 y.2
  unit _ := (Arrow.ident _,C.unit _)
  mul f g := (f.1.comp g.1,C.mul f.2 g.2)
  left f := Prod.ext rfl (C.left f.2)
  right f := Prod.ext rfl (C.right f.2)
  assoc f g h := Prod.ext rfl (C.assoc f.2 g.2 h.2)
  pt := (0,C.pt)
  last x := (Pasting.Graph.collapse x.1,C.last x.2)
  unique f := Prod.ext (Arrow.ext fun i h => Nat.eq_zero_of_le_zero (f.1.bound i h)) (C.unique f.2)
/-- The product of n copies of the simplex category, outer coordinate first. -/
def product : Nat → Cat :=
  Nat.rec base (fun _ C => delta C)
end Positive.Rect
end WeakUnits.Theta

/-! ## Complete n-fold Segal spaces with discrete top homotopy types -/
namespace WeakUnits.Theta.Positive.Rect.Direct
open Pasting (Arrow Simp Map HEquiv WeakMap StringDiagram)
variable {C : Cat} {x y : C.Obj} {a m n : Nat} {Y : Pre (delta C)}
noncomputable section
open Strings (endpoints)
/-- Fix the outer simplicial degree and vary the inner shape. -/ def row (Y : Pre (delta C)) (a : Nat) : Pre C where
  obj t := Y.obj (a,t)
  act {s t} f := Y.act (x := (a,s)) (y := (a,t)) (Arrow.ident a,f)
  ident {t _} z := Y.ident (x := (a,t)) z
  comp {s t r _} f g z :=
    Y.comp (x := (a,s)) (y := (a,t)) (z := (a,r)) (Arrow.ident a,f) (Arrow.ident a,g) z
/-- Apply an outer simplicial operator with the inner shape fixed. -/ def along (Y : Pre (delta C)) (t : C.Obj) (u : Arrow m n) :
    Map (Y.obj (n,t)) (Y.obj (m,t)) := Y.act (u,C.unit t)
/-- The incidence diagram of the outer spine at an inner shape. -/ def string (Y : Pre (delta C)) (a : Nat) (t : C.Obj) : StringDiagram a where
  points := Y.obj (0,t)
  edge _ := Y.obj (1,t)
  src _ := along Y t (Arrow.pick (⟨0,Nat.zero_lt_succ 1⟩ : Fin 2))
  dst _ := along Y t (Arrow.pick (⟨1,Nat.lt_succ_self 1⟩ : Fin 2))
/-- The equivalence must be the particular map restricting to vertices
and successive edges. -/
def Spines (Y : Pre (delta C)) : Prop :=
  ∀ a t, ∃ f : Map (Y.obj (a,t)) (string Y a t).strings, HEquiv f ∧
    ∀ {n} (z : (Y.obj (a,t)).obj n),
    (∀ i, (f.app z).vertex i = (along Y t (Arrow.pick i)).app z) ∧
    (∀ j, (f.app z).column j =
      (along Y t (endpoints j.val (j.val+1) (Nat.le.step Nat.le.refl) j.isLt)).app z)
open Pasting (Meets IdentityFamilies)
/-- The outer degeneracy from objects to identity arrows at the inner point. -/ def unit (Y : Pre (delta C)) := along Y C.pt (Pasting.Graph.collapse 1)
/-- The source of an outer arrow at the inner point. -/ def src (Y : Pre (delta C)) := (string Y 1 C.pt).src (Fin.last 0)
/-- The outer identity degeneracy covers a union of components up to
homotopy. The middle edge of a two-out-of-six diagram lies in it. -/
def Complete (Y : Pre (delta C)) : Prop :=
  IdentityFamilies (unit Y) (src Y) ∧
  ∀ t : (Y.obj (3,C.pt)).obj 0,
    Meets (unit Y) ((along Y C.pt (endpoints 0 2 (by decide) (by decide))).app t) →
    Meets (unit Y) ((along Y C.pt (endpoints 1 3 (by decide) (by decide))).app t) →
    Meets (unit Y) ((along Y C.pt (endpoints 1 2 (by decide) (by decide))).app t)
/-- Injective fibrancy, globularity, the Segal and completeness tests, and their recursive versions on every row. -/ def Iterated : (n : Nat) → Pre (product n) → Prop
  | 0, U => InjectiveFor WeakMap U
  | n+1, U => InjectiveFor WeakMap U ∧
      (∀ t, HEquiv (U.act (x := (0,t)) (y := (0,(product n).pt))
        (Arrow.ident 0,(product n).last t))) ∧
      Spines U ∧ Complete U ∧ ∀ a, Iterated n (row (C := product n) U a)
/-- A pair of vertices of the object space. -/ abbrev Pair (Y : Pre (delta C)) := Fin 2 → (Y.obj (0,C.pt)).obj 0
/-- Extend an object to the specified inner shape by degeneracy. -/ def objAt (Y : Pre (delta C)) (x : C.Obj) (v : (Y.obj (0,C.pt)).obj 0) :=
  ((row Y 0).act (C.last x)).app v
/-- Both faces are the constant simplices at the prescribed pair. -/ def Endpoints (Y : Pre (delta C)) (z : Pair Y) (x : C.Obj) (v : (Y.obj (1,x)).obj n) :=
  (fun i : Fin 2 => (along Y x (Arrow.pick i)).app v) =
  fun i => (Y.obj (0,x)).act (Pasting.Graph.collapse n) (objAt Y x (z i))
/-- The fibre of the arrow space over the two chosen objects. -/ def fixed (Y : Pre (delta C)) (z : Pair Y) (x : C.Obj) : Simp where
  obj n := {v : (Y.obj (1,x)).obj n // Endpoints Y z x v}
  act u v := ⟨(Y.obj (1,x)).act u v.val,funext fun i =>
    ((along Y x (Arrow.pick i)).natural u v.val).trans
      ((congrArg ((Y.obj (0,x)).act u) (congrFun v.property i)).trans
        ((Y.obj (0,x)).comp u (Pasting.Graph.collapse _) _))⟩
  ident v := Subtype.ext ((Y.obj (1,x)).ident v.val)
  comp u w v := Subtype.ext ((Y.obj (1,x)).comp u w v.val)
/-- Extending constant objects commutes with inner restriction. -/ theorem objAt_nat (f : C.hom x y) (v : (Y.obj (0,C.pt)).obj 0) :
    ((row Y 0).act f).app (objAt Y y v) = objAt Y x v :=
  ((row Y 0).comp f (C.last y) v).trans
    (congrArg (fun g => ((row Y 0).act (x := x) (y := C.pt) g).app v) (C.unique _))
/-- Taking an endpoint commutes with inner restriction. -/ theorem along_nat (f : C.hom x y) (i : Fin 2) (v : (Y.obj (1,y)).obj n) :
    (along Y x (Arrow.pick i)).app (((row Y 1).act f).app v) =
      ((row Y 0).act f).app ((along Y y (Arrow.pick i)).app v) := by
  refine (Y.comp (x := (0,x)) (y := (1,x)) (z := (1,y))
    (Arrow.pick i,C.unit x) (Arrow.ident 1,f) v).trans ?_
  refine Eq.trans ?_ (Y.comp (x := (0,x)) (y := (0,y)) (z := (1,y))
    (Arrow.ident 0,f) (Arrow.pick i,C.unit y) v).symm
  exact congrArg (fun u => (Y.act (x := (0,x)) (y := (1,y)) u).app v)
    (Prod.ext rfl ((C.left f).trans (C.right f).symm))
/-- The inner diagram of arrows with both endpoints fixed. -/ def hom (Y : Pre (delta C)) (z : Pair Y) : Pre C where
  obj x := fixed Y z x
  act {x _} f :=
    { app := fun v => ⟨((row Y 1).act f).app v.val,funext fun i =>
        (along_nat f i v.val).trans
          ((congrArg ((row Y 0).act f).app (congrFun v.property i)).trans
            ((((row Y 0).act f).natural (Pasting.Graph.collapse _) _).trans
              (congrArg ((Y.obj (0,x)).act (Pasting.Graph.collapse _)) (objAt_nat f _))))⟩
      natural := fun u v => Subtype.ext (((row Y 1).act f).natural u v.val) }
  ident v := Subtype.ext ((row Y 1).ident v.val)
  comp f g v := Subtype.ext ((row Y 1).comp f g v.val)
/-- All top homs obtained by iterating fixed endpoints are homotopy discrete. -/ def TopDiscrete : (n : Nat) → Pre (product n) → Prop :=
  Nat.rec (motive := fun n => Pre (product n) → Prop)
    (fun U => ∃ (D : Type) (p : Map (U.obj ()) (Pasting.discrete D)), HEquiv p)
    (fun n P U => ∀ z : Pair (C := product n) U, P (hom U z))
open Ordinary (Relative)
/-- The full relative category of presheaves satisfying P, with objectwise weak equivalences. -/ def category (P : Pre C → Prop) : Relative.{1,0} where
  Obj := {X : Pre C // P X}
  Hom X Y := Transform X.val Y.val
  one _ := Transform.id _
  mul f g := f.thenMap g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ t, WeakMap (f.val t)
/-- All transformations between the specified diagrams, with pointwise
weak equivalences of simplicial sets. -/
def models (n : Nat) :=
  category (C := product n) fun U => Iterated n U ∧ TopDiscrete n U
end
end WeakUnits.Theta.Positive.Rect.Direct
namespace WeakUnits.Tamsamani
open Ordinary (Relative RelFun)
/-- A functor preserves and reflects weak equivalences. -/ def DetectsWeak {C D : Relative.{1,0}} (F : RelFun C D) : Prop :=
  ∀ {X Y} (f : C.Hom X Y), D.weak (F.map f) ↔ C.weak f
end WeakUnits.Tamsamani
namespace WeakUnits.Cells.Algebraic
open Ordinary (RelFun DiagramInverses)
open Tamsamani (DetectsWeak)
open Theta.Positive.Rect.Direct (models)
noncomputable section
/-- Theorems 1.1 and 1.2 in the complete four-fold model. The maps p
from realized representatives can be taken natural up to homotopy.
Their inverses q work at every shape of the presheaf. -/
theorem presentation_diagrams :
    ∃ (F : RelFun source (models 4)) (G : RelFun (models 4) source),
      DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧
      ∃ (p : ∀ X, (models 4).Hom (F.obj (G.obj X)) X)
        (q : ∀ X, (models 4).Hom X (F.obj (G.obj X))),
        (∀ X, (models 4).weak (p X) ∧ (models 4).weak (q X)) ∧
        (∀ X t, Pasting.Homotopic (((p X).thenMap (q X)).val t) (Pasting.identity _) ∧
          Pasting.Homotopic (((q X).thenMap (p X)).val t) (Pasting.identity _)) ∧
        ∀ {X Y} (f : (models 4).Hom X Y) t,
          Pasting.Homotopic (((F.map (G.map f)).thenMap (p Y)).val t)
            (((p X).thenMap f).val t) := by sorry
end
end WeakUnits.Cells.Algebraic
