module
public import Std

@[expose] public section
/-!
# Strict four-categories and Tamsamani four-categories

Corollary 15.2, stated by giving relative functors in both directions.
On the strict side the unit comparison is required on **each** small
relative diagram. On the Tamsamani side one natural zigzag compares
the entire composite with the identity. These are the comparison data
of Section 13. The solution also proves their implications for both
ordinary and infinity-categorical localization.

The second statement names all cells, requires both functors to
detect weak equivalences, and tests comparison of diagrams using
one common strict refinement over the given index.

The strict models carry no chosen units. The source
uses the intrinsic translation criterion of Section 14. A layer records
cells at a fixed degree, indexed by literal parallel boundaries.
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

/-! ## The recursive Tamsamani category

The last simplicial variable is discrete by recursion. Hom objects are
strict fibres of the two vertex maps. The comparison on each tuple
uses equivalences in one lower dimension. -/
namespace WeakUnits.Tamsamani
universe u v w
/-- A monotone map from [k] to [l]. -/
structure Delta (k l : Nat) where
  app : Fin (k+1) → Fin (l+1)
  mono : ∀ i j, i ≤ j → app i ≤ app j
namespace Delta
variable {k l m : Nat}
/-- Identity on [k]. -/
def ident (k : Nat) : Delta k k := ⟨id, fun _ _ h => h⟩
/-- Ordinal maps composed in execution order. -/
def comp (f : Delta k l) (g : Delta l m) : Delta k m :=
  ⟨fun i => g.app (f.app i), fun i j h => g.mono _ _ (f.mono i j h)⟩
/-- The ith vertex. -/
def point (i : Fin (k+1)) : Delta 0 k := ⟨fun _ => i, fun _ _ _ => Fin.le_refl i⟩
/-- The unique map to [0]. -/
def drop (k : Nat) : Delta k 0 := ⟨fun _ => 0, fun _ _ _ => Fin.le_refl _⟩

/-- An ordinal map is determined by its values. -/ theorem ext {a b : Delta k l} (h : ∀ i, a.app i = b.app i) : a = b := by
  cases a; cases b; cases funext h; rfl
/-- Postcomposing with the identity leaves an ordinal map unchanged. -/ @[simp] theorem comp_id (f : Delta k l) : f.comp (ident l) = f := rfl
/-- All composites to the one-point ordinal agree. -/ @[simp] theorem comp_drop (f : Delta k l) : f.comp (drop l) = drop k := rfl
/-- The edge with the specified ordered endpoints, allowing repetition. -/ def edge (i j : Fin (k+1)) (h : i ≤ j) : Delta 1 k where
  app a := if a.val = 0 then i else j
  mono := by
    intro a b e
    split <;> split
    · exact Fin.le_refl _
    · exact h
    · rename_i ha hb; exact False.elim (ha (Nat.eq_zero_of_le_zero (Nat.le_trans e (Nat.le_of_eq hb))))
    · exact Fin.le_refl _
end Delta

/-- A horizontal multidegree, outer coordinate first. -/
def Shape : Nat → Type
  | 0 => Unit
  | n+1 => Nat × Shape n
/-- The all-zero multidegree. -/
def zero : (n : Nat) → Shape n
  | 0 => ()
  | n+1 => (0, zero n)
/-- The horizontal maps of a rectangular multisimplex. -/
def Op : {n : Nat} → Shape n → Shape n → Type
  | 0, _, _ => Unit
  | n+1, p, q => Delta p.1 q.1 × Op (n := n) p.2 q.2

namespace Op
/-- Identity of a multidegree. -/
def ident : {n : Nat} → (p : Shape n) → Op p p
  | 0, _ => ()
  | n+1, p => (Delta.ident p.1, ident (n := n) p.2)
/-- Componentwise horizontal composition. -/
def comp : {n : Nat} → {p q r : Shape n} → Op p q → Op q r → Op p r
  | 0, _, _, _, _, _ => ()
  | n+1, _, _, _, f, g => (f.1.comp g.1, comp (n := n) f.2 g.2)
/-- Unique operator to the all-zero multidegree. -/
def drop : {n : Nat} → (p : Shape n) → Op p (zero n)
  | 0, _ => ()
  | n+1, p => (Delta.drop p.1, drop (n := n) p.2)
variable {n : Nat} {p q r : Shape n}
/-- Precomposition by the identity leaves a multi-index map unchanged. -/ @[simp] theorem id_comp (f : Op p q) : comp (ident p) f = f := by
  induction n with
  | zero => cases f; rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)
/-- Postcomposition by the identity leaves a multi-index map unchanged. -/ @[simp] theorem comp_id (f : Op p q) : comp f (ident q) = f := by
  induction n with
  | zero => cases f; rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)
/-- Every map to the all-zero multi-index is the projection. -/ @[simp] theorem comp_drop (f : Op p q) : comp f (drop q) = drop p := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext rfl (ih f.2)

/-- The two operators agree down to some horizontal direction in which
the source is [0]. The remaining inner operators may be arbitrary. -/
def Agree : {n : Nat} → {p q : Shape n} → Op p q → Op p q → Prop
  | 0, _, _, _, _ => False
  | n+1, p, _, a, b => a.1 = b.1 ∧ (p.1 = 0 ∨ Agree (n := n) a.2 b.2)
end Op

/-- Strictly functorial multisimplicial space. -/
structure Space (n : Nat) where
  pt : Shape n → Nat → Type u
  res : ∀ {p q k l}, Op p q → Delta k l → pt q l → pt p k
  ident : ∀ {p k} (x : pt p k), res (Op.ident p) (Delta.ident k) x = x
  comp : ∀ {p q r k l m} (a : Op p q) (b : Op q r) (s : Delta k l) (t : Delta l m)
    (x : pt r m), res a s (res b t x) = res (Op.comp a b) (s.comp t) x

variable {n : Nat} {X : Space.{u} n} {Y : Space.{v} n} {Z : Space.{w} n}
/-- Naturality with respect to every horizontal and vertical operator. -/
structure Hom (X : Space.{u} n) (Y : Space.{v} n) where
  app : ∀ {p k}, X.pt p k → Y.pt p k
  nat : ∀ {p q k l} (a : Op p q) (s : Delta k l) (x : X.pt q l),
    app (X.res a s x) = Y.res a s (app x)
/-- Composition of natural transformations in execution order. -/
def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨fun x => g.app (f.app x),fun a s x => by rw [f.nat,g.nat]⟩

/-- All horizontal vertex restrictions, at every depth, are constant
in the directions remaining below the vertex, including space. -/
def Good (X : Space n) {q l} (x : X.pt q l) : Prop :=
  ∀ {p k} (a b : Op p q), Op.Agree a b → ∀ s t : Delta k l,
    X.res a s x = X.res b t x

/-- Every simplex has constant inner directions at horizontal vertices. -/
def Globular (X : Space n) : Prop := ∀ {p k} (x : X.pt p k), Good X x
/-- Identity on a multisimplicial space. -/ def Hom.id (X : Space n) : Hom X X := ⟨fun x => x,fun _ _ _ => rfl⟩
end WeakUnits.Tamsamani
namespace WeakUnits.Tamsamani
universe u v
variable {n m k l : Nat} {p q : Shape n}
  {X : Space.{u} (n+1)}
/-- Adjoin an outer simplicial degree. -/
abbrev cons (m : Nat) (p : Shape n) : Shape (n+1) := (m,p)
/-- Adjoin an outer ordinal operator. -/
abbrev join {m r : Nat} (a : Delta m r) (b : Op p q) : Op (cons m p) (cons r q) := (a,b)
/-- Object tuples in the outer direction at inner and vertical degree zero. -/
abbrev Tuple (X : Space (n+1)) (m : Nat) := Fin (m+1) → X.pt (cons 0 (zero n)) 0

/-- All outer vertex restrictions are constant at the prescribed vertices. -/
def Over (X : Space (n+1)) (a : Tuple X m) (x : X.pt (cons m p) k) : Prop :=
  ∀ i, X.res (join (Delta.point i) (Op.ident p)) (Delta.ident k) x =
    X.res (join (Delta.ident 0) (Op.drop p)) (Delta.drop k) (a i)

variable {a : Tuple X m} {x : X.pt (cons m p) k}

/-- Restricting a vertex equation gives the same equation at the new parameter. -/ theorem Over.restrict (h : Over X a x) (i : Fin (m+1)) (b : Op q p) (s : Delta l k) :
    X.res (join (Delta.point i) b) s x =
      X.res (join (Delta.ident 0) (Op.drop q)) (Delta.drop l) (a i) := by
  have r := congrArg (fun y => X.res (join (Delta.ident 0) b) s y) (h i)
  simp only [X.comp, Delta.comp_id, Delta.comp_drop] at r
  change X.res (join (Delta.point i) (Op.comp b (Op.ident p))) s x =
    X.res (join (Delta.ident 0) (Op.comp b (Op.drop p))) (Delta.drop l) (a i) at r
  rw [Op.comp_id,Op.comp_drop] at r
  exact r

/-- Inner restriction preserves the prescribed outer tuple. -/ theorem Over.res (h : Over X a x) (b : Op q p) (s : Delta l k) :
    Over X a (X.res (join (Delta.ident m) b) s x) := by
  intro i
  rw [X.comp]
  change X.res (join (Delta.point i) (Op.comp (Op.ident q) b)) s x = _
  rw [Op.id_comp]
  exact h.restrict i b s

/-- The strict fibre of the vertex map at the tuple of constant sections. -/
def fibre (X : Space (n+1)) (a : Tuple X m) : Space n where
  pt p k := {x : X.pt (cons m p) k // Over X a x}
  res b s x := ⟨_,Over.res x.property b s⟩
  ident x := Subtype.ext (X.ident x.val)
  comp b c s t x := Subtype.ext (X.comp (join (Delta.ident m) b)
    (join (Delta.ident m) c) s t x.val)
/-- Evaluation at an outer simplicial degree. -/
def layer (X : Space (n+1)) (m : Nat) : Space n where
  pt p k := X.pt (cons m p) k
  res b s x := X.res (join (Delta.ident m) b) s x
  ident x := X.ident x
  comp b c s t x := X.comp (join (Delta.ident m) b) (join (Delta.ident m) c) s t x
variable {n m r k l : Nat} {p q : Shape n}
  {X : Space.{u} (n+1)} {Y : Space.{v} (n+1)} {a : Tuple X m}

/-- Restrict the outer tuple, then take the corresponding map of inner fibres. -/
def fibreMap (X : Space (n+1)) (a : Tuple X m) (d : Delta r m) :
    Hom (fibre X a) (fibre X (a ∘ d.app)) where
  app := fun {p k} x => ⟨X.res (join d (Op.ident p)) (Delta.ident k) x.val,by
    intro i
    rw [X.comp]
    change X.res (join (Delta.point (d.app i)) (Op.comp (Op.ident p) (Op.ident p)))
      (Delta.ident k) x.val = _
    rw [Op.id_comp]
    exact x.property (d.app i)⟩
  nat := by
    intro p q k l b s x
    apply Subtype.ext
    change X.res (join d (Op.ident p)) (Delta.ident k)
      (X.res (join (Delta.ident m) b) s x.val) =
      X.res (join (Delta.ident r) b) s
        (X.res (join d (Op.ident q)) (Delta.ident l) x.val)
    rw [X.comp,X.comp]
    change X.res (join d (Op.comp (Op.ident p) b)) s x.val =
      X.res (join d (Op.comp b (Op.ident q))) s x.val
    rw [Op.id_comp,Op.comp_id]

/-- The induced map between the fibres over a tuple and its image. -/ def fibreNat (f : Hom X Y) (a : Tuple X m) :
    Hom (fibre X a) (fibre Y (fun i => f.app (a i))) where
  app := fun {p k} x => ⟨f.app x.val,by
    intro i
    rw [← f.nat,← f.nat,x.property i]⟩
  nat b s x := Subtype.ext (f.nat _ _ _)
end WeakUnits.Tamsamani
namespace WeakUnits.Tamsamani
universe u v
variable {n m k : Nat} {p : Shape n} {I : Type v} (A : I → Space.{u} n)

/-- The degreewise product indexed by the given family. -/ def product : Space n where
  pt q l := ∀ i, (A i).pt q l
  res b s x := fun i => (A i).res b s (x i)
  ident x := funext fun i => (A i).ident (x i)
  comp b c s t x := funext fun i => (A i).comp b c s t (x i)
end WeakUnits.Tamsamani
namespace WeakUnits.Tamsamani
universe u v
variable {n k l : Nat} {p : Shape n}
/-- Restrict only the space coordinate. -/
def vertical (X : Space n) (s : Delta k l) (x : X.pt p l) :=
  X.res (Op.ident p) s x
namespace Transfer
variable {X Y : Space.{u} n}
/-- Bijection in each multi-index and simplicial degree. -/ def Iso (e : Hom X Y) : Prop := ∀ p k,
    Function.Injective (e.app (p := p) (k := k)) ∧
    Function.Surjective (e.app (p := p) (k := k))
variable {n m : Nat} {U : Space.{u} (n+1)}

/-- Restriction to consecutive outer edges of a tuple, in any dimension. -/
def spineEdge (i : Fin m) : Delta 1 m := Delta.edge i.castSucc i.succ (Nat.le_succ i.val)

/-- The fibre over the ith pair of consecutive objects. -/ def edgeFibre (a : Tuple U m) (i : Fin m) := fibre U (a ∘ (spineEdge i).app)

/-- Restriction from the outer string to its consecutive edges. -/ def segalMap (a : Tuple U m) : Hom (fibre U a) (product (edgeFibre a)) where
  app z i := (fibreMap U a (spineEdge i)).app z
  nat b s z := funext fun i => (fibreMap U a (spineEdge i)).nat b s z
end Transfer
end WeakUnits.Tamsamani
namespace WeakUnits.Tamsamani.Recursive
universe u
variable {n : Nat}
/-- Constancy in the last simplicial direction. -/
def IsSet (X : Space n) : Prop :=
  ∀ {p k l} (x : X.pt p k) (s t : Delta l k), vertical X s x = vertical X t x
end WeakUnits.Tamsamani.Recursive
namespace WeakUnits.Tamsamani.Recursive.Essential
open Transfer
universe u v
variable {n m k : Nat} {p : Shape n} {X Y Z A B : Space.{u} n}
    {U V : Space.{u} (n+1)} {I : Type v}

/-- The vertices at the all-zero multi-index. -/ abbrev Obj (X : Space n) := X.pt (zero n) 0
/-- Outer m-simplices at the inner point and parameter zero. -/ abbrev Cell (U : Space (n+1)) (m : Nat) := U.pt (cons m (zero n)) 0

/-- The equivalence relation generated by r. -/ inductive Closure {T : Type u} (r : T → T → Prop) : T → T → Prop
  | step {x y} : r x y → Closure r x y
  | refl (x) : Closure r x x
  | sym {x y} : Closure r x y → Closure r y x
  | trans {x y z} : Closure r x y → Closure r y z → Closure r x z

/-- The ordered tuple of two objects. -/ def pair (U : Space (n+1)) (x y : Obj U) : Tuple U 1 :=
  fun i => if i.val = 0 then x else y

/-- The given relation between two representatives in the same hom fibre. -/ def Related (R : (X : Space.{u} n) → Obj X → Obj X → Prop)
    (x y : Obj U) (a b : Cell U 1) : Prop :=
  ∃ i j : Obj (fibre U (pair U x y)), i.val = a ∧ j.val = b ∧ R _ i j

/-- Restrict a string to an ordinal edge. -/ def face (d : Delta 1 m) (z : Cell U m) : Cell U 1 :=
  U.res (join d (Op.ident (zero n))) (Delta.ident 0) z

/-- Two triangles exhibit inverse arrows up to the given relation, with long edges related to identities. -/ def Step (R : (X : Space.{u} n) → Obj X → Obj X → Prop) (U : Space.{u} (n+1))
    (x y : Obj U) : Prop :=
  ∃ t s : Cell U 2,
    Related R x y (face (spineEdge 0) t) (face (spineEdge 1) s) ∧
    Related R y x (face (spineEdge 1) t) (face (spineEdge 0) s) ∧
    Related R x x (face (Delta.edge 0 2 (by decide)) t) (face (Delta.drop 1) x) ∧
    Related R y y (face (Delta.edge 0 2 (by decide)) s) (face (Delta.drop 1) y)

/-- Equivalence of objects generated by pairs of inverse triangles. -/
def Eqv : {n : Nat} → (X : Space.{u} n) → Obj X → Obj X → Prop
  | 0, _ => Eq
  | n+1, X => Closure (Step (Eqv (n := n)) X)
/-- Recursive full faithfulness, with essential surjectivity at each
positive depth and an invertible map of sets at the base. -/
def DK : {n : Nat} → {X Y : Space.{u} n} → Hom X Y → Prop
  | 0, _, _, f => Iso f
  | n+1, X, Y, f => (∀ y : Obj Y, ∃ x : Obj X, Eqv Y (f.app x) y) ∧
      ∀ a : Tuple X 1, DK (n := n) (fibreNat f a)
/-- The tuple version avoids any choice of inverses to the Segal maps. -/
def Tuples {n : Nat} : Space.{u} n → Prop :=
  Nat.rec (motive := fun k => Space.{u} k → Prop) IsSet
    (fun _ P X => Globular X ∧ (∀ m, P (layer X m)) ∧
      ∀ m (a : Tuple X m), DK (segalMap a)) n

/-- The relative category of Tamsamani diagrams with recursive DK equivalences. -/ def tupleSets (n : Nat) : Ordinary.Relative.{u+1,u} where
  Obj := {X : Space.{u} n // Tuples X}
  Hom X Y := Hom X.val Y.val
  one X := Hom.id X.val
  mul f g := f.comp g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := DK f
end WeakUnits.Tamsamani.Recursive.Essential

namespace WeakUnits.Cells.Algebraic
open Ordinary (RelFun DiagramInverses)
open Tamsamani.Recursive.Essential (tupleSets)
/-- There are strict relative functors both ways. On every small
diagram of strict models the first composite is connected to the
original diagram by a zigzag of objectwise Dwyer–Kan equivalences.
On Tamsamani four-categories the reverse comparison is global. -/
theorem corollary_diagrams :
    ∃ F : RelFun source (tupleSets.{0} 4), ∃ G : RelFun (tupleSets.{0} 4) source,
      DiagramInverses F G := by sorry
end WeakUnits.Cells.Algebraic

namespace WeakUnits.Ordinary
/-- A common source with objectwise weak natural maps to both diagrams. -/ def DiagramSpan {I : Relative.{0,0}} {C : Relative.{1,0}} (A B : RelFun I C) : Prop :=
  ∃ M : RelFun I C, Nonempty (Change M A) ∧ Nonempty (Change M B)
end WeakUnits.Ordinary
namespace WeakUnits.Tamsamani
open Ordinary (Relative RelFun)
/-- A functor preserves and reflects weak equivalences. -/ def DetectsWeak {C D : Relative.{1,0}} (F : RelFun C D) : Prop :=
  ∀ {X Y} (f : C.Hom X Y), D.weak (F.map f) ↔ C.weak f
end WeakUnits.Tamsamani

namespace WeakUnits.Tamsamani.Named
open Ordinary (RelFun DiagramInverses Zigzag DiagramSpan)
open Recursive.Essential (Obj Eqv pair tupleSets)
open Cells
open Cells.Algebraic (source)
variable {B : Type} {d n : Nat} {S : Signature B d} {A : Layer S}
/-- Object labels at each fixed boundary. -/ abbrev Labels (A : Layer S) (X : B → Space.{0} n) :=
  ∀ b, A.X b → Obj (X b)

/-- The labels identify the given classes with equivalence classes of target objects. -/ def Recognizes {X : B → Space.{0} n} (R : Parallel A) (t : Labels A X) :=
  ∀ b, StrictMap.OnFibre (t b) (R b) (Eqv (X b))

/-- The hom fibre between the labels of the two boundary cells. -/ def targets {X : B → Space.{0} (n+1)} (t : Labels A X) (b : A.Ends) : Space.{0} n :=
  fibre (X b.wall) (pair _ (t _ b.src) (t _ b.tgt))

/-- Object and cell labels through degree four inducing the required bijections of classes. -/ structure Labelling (U : Four.{0}) (X : Space.{0} 4) where
  t₀ : Labels (objects U.O) (fun _ => X)
  t₁ : Labels U.one (targets t₀)
  t₂ : Labels U.two (targets t₁)
  t₃ : Labels U.three (targets t₂)
  t₄ : Labels U.four (targets t₃)
  h₀ : Recognizes (A := objects U.O) (X := fun _ => X) (fun _ => StrictMap.rel0 U) t₀
  h₁ : Recognizes U.rel1 t₁
  h₂ : Recognizes U.rel2 t₂
  h₃ : Recognizes U.rel3 t₃
  h₄ : ∀ b, Function.Injective (t₄ b) ∧ Function.Surjective (t₄ b)
variable {U V : Four.{0}} {X Y : Space.{0} 4}
/-- Compatibility of a strict map and a diagram map with all five label functions. -/ def SetAction (l : Labelling U X) (r : Labelling V Y)
    (u : StrictMap U V) (g : Hom X Y) :=
  (∀ x : U.O, g.app (l.t₀ .unit x) = r.t₀ .unit (u.obj x)) ∧
  (∀ b x, g.app (l.t₁ b x).val = (r.t₁ _ (u.one.val b x)).val) ∧
  (∀ b x, g.app (l.t₂ b x).val.val = (r.t₂ _ (u.two.val b x)).val.val) ∧
  (∀ b x, g.app (l.t₃ b x).val.val.val = (r.t₃ _ (u.three.val b x)).val.val.val) ∧
  ∀ b x, g.app (l.t₄ b x).val.val.val.val = (r.t₄ _ (u.four.val b x)).val.val.val.val
/-- Choose labels for every source object naturally in strict functors. -/ def Labelled (F : Ordinary.RelFun source (tupleSets.{0} 4)) :=
  ∃ t : ∀ A : source.Obj, Labelling A.val (F.obj A).val,
    ∀ {A B : source.Obj} (f : source.Hom A B), SetAction (t A) (t B) f.val (F.map f)
/-- A labelled pair detecting weak equivalences in both directions and characterizing diagram zigzags by strict spans. -/ def Comparison (F : RelFun source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) source) :=
  Labelled F ∧ DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧
  ∀ (I : Ordinary.Relative.{0,0}),
    (∀ A B : RelFun I source, Zigzag (A.follow F) (B.follow F) ↔ DiagramSpan A B) ∧
    (∀ X Y : RelFun I (tupleSets.{0} 4), Zigzag X Y ↔ DiagramSpan (X.follow G) (Y.follow G)) ∧
    ∀ (X : RelFun I (tupleSets.{0} 4)) (A : RelFun I source),
      Zigzag X (A.follow F) ↔ DiagramSpan A (X.follow G)
/-- The strict functor carries a strictly natural label for every
original cell. Every comparison of diagrams can be tested using a
single common refinement in the strict source. -/
theorem labelled_corollary :
    ∃ (F : RelFun source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) source),
      Comparison F G := by sorry
end WeakUnits.Tamsamani.Named
