module
public import Std
@[expose] public section
/-! # Strict composition and weak units in dimension four
Theorem `strict_theta` compares the cellwise source of §14 with complete Θ₄-spaces.
The same functors select representatives and give the diagram comparison in §13.
No unit selector belongs to the input data. -/
/-! ## Cells over parallel boundaries and strict partial compositions -/
namespace WeakUnits.Fibres
universe u v
variable {B : Type u} {X : B → Type v} {directions : Nat} {P : Fin directions → B → B → B → Prop}
/-- A product of cells for each composable pair of boundaries. -/ abbrev Ops (Y : B → Type v) (P : Fin directions → B → B → B → Prop) := ∀ {i a b c}, P i a b c → Y a → Y b → Y c
/-- Associativity and interchange for all defined composites. -/ def Strict {Y : B → Type v} (m : Ops Y P) : Prop :=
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
/-- Allowed products of boundaries below dimension d, with unique outputs and coherent triples and rectangles. -/ structure Signature (B : Type u) (d : Nat) (directions : Nat := 4) where
  P : Fin directions → B → B → B → Prop
  below : ∀ {i a b c}, P i a b c → i.val < d
  unique : ∀ {i a b c f}, P i a b c → P i a b f → c = f
  triple : ∀ {i a b c e f}, P i a b e → P i b c f →
    ∃ g, P i e c g ∧ P i a f g
  rect : ∀ {i j a b c d e f g h}, i < j → P j a b e → P j c d f →
    P i a c g → P i b d h → ∃ k, P i e f k ∧ P j g h k
variable {B C E : Type u} {d directions : Nat} {S : Signature B d directions}
    {T : Signature C d directions} {U : Signature E d directions}
/-- Cells over each boundary with strictly associative, interchanging products. -/ structure Layer (S : Signature B d directions) where
  X : B → Type u
  op : Ops X S.P
  laws : Strict (P := S.P) (Y := X) op
/-- The unique empty boundary in dimension zero supports no products. -/ def initial (directions : Nat := 4) : Signature PUnit.{u+1} 0 directions :=
  ⟨fun _ _ _ _ => False, fun h => False.elim h, fun h => False.elim h, fun h => False.elim h,
   fun _ h => False.elim h⟩
/-- A set viewed as a layer of objects. -/ def objects (O : Type u) (directions : Nat := 4) : Layer (initial directions) where
  X _ := O
  op h := False.elim h
  laws := ⟨fun h => False.elim h,fun _ h => False.elim h⟩
namespace Layer
variable (A : Layer S)
/-- A pair of parallel cells, the boundary of a cell one dimension higher. -/ structure Ends where
  wall : B
  src : A.X wall
  tgt : A.X wall
/-- Multiply boundaries componentwise in a lower direction or concatenate across a common middle face. -/ inductive Join : Fin directions → A.Ends → A.Ends → A.Ends → Prop
  | low {i a b c} (p : S.P i a b c) (x x' : A.X a) (y y' : A.X b) :
    Join i ⟨a,x,x'⟩ ⟨b,y,y'⟩ ⟨c,A.op p x y,A.op p x' y'⟩
  | top {i : Fin directions} (hi : i.val = d) {a} (x y z : A.X a) : Join i ⟨a,x,y⟩ ⟨a,y,z⟩ ⟨a,x,z⟩
/-- Every admissible direction lies below the next dimension. -/ theorem bound {i a b c} (p : A.Join i a b c) : i.val < d+1 := by
  cases p with
  | low p => exact Nat.lt_succ_of_lt (S.below p)
  | top h => exact Nat.lt_succ_of_le (Nat.le_of_eq h)
/-- Two composable boundaries have a unique composite boundary. -/ theorem unique {i a b c f} (p : A.Join i a b c) (q : A.Join i a b f) : c = f := by
  cases p with
  | low p => cases q with
    | low q => cases S.unique p q; rfl
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
  | top h => cases q with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => rfl
/-- A composable triple of boundaries admits both bracketings with the same result. -/ theorem triple {i a b c e f} (ab : A.Join i a b e) (bc : A.Join i b c f) :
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
/-- Both compositions of a matching rectangle produce the same boundary. -/ theorem rect {i j a b c e f g h l} (ij : i < j) (ab : A.Join j a b f)
    (ce : A.Join j c e g) (ac : A.Join i a c h) (be : A.Join i b e l) :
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
/-- The signature on pairs of parallel cells. -/ def next : Signature A.Ends (d+1) directions := ⟨A.Join,A.bound,A.unique,A.triple,A.rect⟩
end Layer
/-! ## Free extension by typed binary products, modulo associativity and interchange -/
/-- Typed expressions in generators and admissible binary products. -/ inductive Term (S : Signature B d directions) (G : B → Type u) : B → Type u
  | gen {a} (x : G a) : Term S G a
  | mul {i a b c} (p : S.P i a b c) : Term S G a → Term S G b → Term S G c
variable {G : B → Type u}
/-- The congruence generated by associativity and interchange. -/ inductive Eqn : ∀ {a}, Term S G a → Term S G a → Prop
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
/-- Equality of formal composites modulo the strict laws. -/ def laws (S : Signature B d directions) (G : B → Type u) (a : B) : Setoid (Term S G a) := ⟨Eqn,⟨.same,.sym,.seq⟩⟩
/-- The product on equivalence classes of terms. -/ def node {i a b c} (p : S.P i a b c) : Quotient (laws S G a) → Quotient (laws S G b) → Quotient (laws S G c) :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (.mul p x y))
    (fun _ _ _ _ h k => Quotient.sound (Eqn.cong p h k))
/-- The free layer on the specified generators. -/ def free (S : Signature B d directions) (G : B → Type u) : Layer S where
  X a := Quotient (laws S G a)
  op p := node p
  laws := by
    constructor
    · intro i a b c d e f p q r s x y z
      exact Quotient.inductionOn₃ x y z fun _ _ _ => Quotient.sound (Eqn.assoc p q r s _ _ _)
    · intro i j a b c d e f g h k ij p q r s t u x y z w
      induction w using Quotient.inductionOn with | _ w =>
      exact Quotient.inductionOn₃ x y z fun _ _ _ => Quotient.sound (Eqn.exchange ij p q r s t u _ _ _ w)
/-- A map over fixed boundaries respects all defined products. -/ def Preserves (Y Z : Layer S) (f : ∀ a, Y.X a → Z.X a) : Prop :=
  ∀ {i a b c} (p : S.P i a b c) (x : Y.X a) (y : Y.X b),
    f c (Y.op p x y) = Z.op p (f a x) (f b y)
/-- A change of boundaries taking composable pairs to composable pairs. -/ structure FaceMap (S : Signature B d directions) (T : Signature C d directions) where
  map : B → C
  joint : ∀ {i a b c}, S.P i a b c → T.P i (map a) (map b) (map c)
namespace FaceMap
variable (f : FaceMap S T)
/-- The identity on boundaries. -/ def ident (S : Signature B d directions) : FaceMap S S := ⟨id, fun h => h⟩
/-- Reindex cells along the boundary map. -/ def pull (Y : Layer T) : Layer S where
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
/-- A set of objects and four successive layers of parallel cells, with no specified units. -/ structure Four where
  O : Type u
  one : Layer (objects O).next
  two : Layer one.next
  three : Layer two.next
  four : Layer three.next
/-! ## Identity actions and isomorphisms in successive ordinary truncations -/
/-- A relation on each fibre of parallel cells. -/ abbrev Parallel (A : Layer S) := ∀ b, A.X b → A.X b → Prop
variable {X : Layer S} (Y : Layer X.next) (i : Fin directions) (h : i.val = d)
/-- Cells one dimension higher with the given source and target. -/ abbrev Hom (Y : Layer X.next) {a} (x y : X.X a) := Y.X ⟨a,x,y⟩
/-- Composition along the common middle face. -/ def times {a} {x y z : X.X a} : Hom Y x y → Hom Y y z → Hom Y x z := Y.op (i := i) (Layer.Join.top h x y z)
/-- Left and right multiplication by the endomorphism preserve every incident cell up to the given relation. -/ def Acts (R : Parallel Y) {a} {x : X.X a} (e : Hom Y x x) : Prop :=
  (∀ (y : X.X a) (f : Hom Y x y), R _ (times Y i h e f) f) ∧
  (∀ (y : X.X a) (f : Hom Y y x), R _ (times Y i h f e) f)
/-- Every cell admits an endomorphism acting as a two-sided unit. -/ def HasUnits (R : Parallel Y) : Prop := ∀ a (x : X.X a), ∃ e : Hom Y x x, Acts Y i h R e
/-- Two cells admit arrows in both directions whose composites act as units. -/ def Adjacent (R : Parallel Y) : Parallel X :=
  fun _ x y => ∃ f : Hom Y x y, ∃ g : Hom Y y x,
    Acts Y i h R (times Y i h f g) ∧ Acts Y i h R (times Y i h g f)
namespace Four
variable (A : Four)
/-- Parallel four-cells are related by equality. -/ def equal4 : Parallel A.four := fun _ => Eq
/-- Equivalence of three-cells via inverse four-cells. -/ def rel3 : Parallel A.three := Adjacent A.four 3 rfl A.equal4
/-- Equivalence of two-cells modulo equivalence of three-cells. -/ def rel2 : Parallel A.two := Adjacent A.three 2 rfl A.rel3
/-- Equivalence of one-cells modulo equivalence of two-cells. -/ def rel1 : Parallel A.one := Adjacent A.two 1 rfl A.rel2
end Four
/-- Lower products of unit endomorphisms act as units on the product. -/ def CompatibleUnits (Y : Layer X.next) (i : Fin directions) (h : i.val = d) (R : Parallel Y) : Prop :=
  ∀ {j a b c} (p : S.P j a b c) (x : X.X a) (y : X.X b)
    (e : Hom Y x x) (f : Hom Y y y), Acts Y i h R e → Acts Y i h R f →
      Acts Y i h R (x := X.op p x y) (Y.op (.low p x x y y) e f)
/-- Composition of changes of boundary. -/ def FaceMap.seq (f : FaceMap S T) (g : FaceMap T U) : FaceMap S U := ⟨fun x => g.map (f.map x),fun h => g.joint (f.joint h)⟩
/-- A product-preserving map of layers over a given map of boundaries. -/ structure Step (f : FaceMap S T) (X : Layer S) (Y : Layer T) where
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
/-- A function as a map in degree zero. -/ def onObjects (f : B → C) : Step (FaceMap.ident initial) (objects B) (objects C) := ⟨fun _ => f,fun h => False.elim h⟩
/-! ## Strict maps and the recursive tests for preserving units and detecting equivalences -/
/-- A map on objects and cells preserving every boundary and product. -/ structure StrictMap (A B : Four) where
  obj : A.O → B.O
  one : Step (onObjects obj).next A.one B.one
  two : Step one.next A.two B.two
  three : Step two.next A.three B.three
  four : Step three.next A.four B.four
namespace StrictMap
variable {A B C : Four.{u}}
/-- The identity strict functor. -/ def ident (A : Four) : StrictMap A A := ⟨id,Step.ident _,Step.ident _,Step.ident _,Step.ident _⟩
/-- Strict functor composition in execution order. -/ def seq (p : StrictMap A B) (q : StrictMap B C) : StrictMap A C :=
  ⟨fun x => q.obj (p.obj x),p.one.seq q.one,p.two.seq q.two,
   p.three.seq q.three,p.four.seq q.four⟩
/-- The layer map carries each endomorphism acting as a unit to one acting as a unit. -/ def Keeps {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {b : FaceMap S T} {X : Layer S} {Y : Layer T}
    {U : Layer X.next} {V : Layer Y.next} (p : Step b X Y) (q : Step p.next U V)
    (i : Fin directions) (h : i.val = d) (R : Parallel U) (R' : Parallel V) : Prop :=
  ∀ a (x : X.X a) (e : Hom U x x), Acts U i h R e →
    Acts V i h R' (x := p.val a x) (q.val _ e)
variable {f : StrictMap A B} {g : StrictMap B C}
/-- The four unit preservation tests for a strict functor. -/ structure Unital (f : StrictMap A B) : Prop where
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
/-- A map preserves and reflects the relation and hits every class. -/ structure OnFibre {X Y : Type u} (p : X → Y) (R : X → X → Prop) (S : Y → Y → Prop) : Prop where
  detects : ∀ x y, R x y ↔ S (p x) (p y)
  onto : ∀ y, ∃ x, S (p x) y
/-- Objects connected by one-cells inverse up to the unit actions. -/ def rel0 (A : Four) : A.O → A.O → Prop := Adjacent A.one ⟨0,Nat.zero_lt_succ 3⟩ rfl A.rel1 PUnit.unit
/-- The DK test by classes on objects and every parallel fibre, using equality in degree four. -/ structure Weak (f : StrictMap A B) : Prop where
  obj : OnFibre f.obj (rel0 A) (rel0 B)
  one : ∀ a, OnFibre (f.one.val a) (A.rel1 a) (B.rel1 _)
  two : ∀ a, OnFibre (f.two.val a) (A.rel2 a) (B.rel2 _)
  three : ∀ a, OnFibre (f.three.val a) (A.rel3 a) (B.rel3 _)
  four : ∀ a, Function.Injective (f.four.val a) ∧ Function.Surjective (f.four.val a)
end StrictMap
end WeakUnits.Cells
/-! ## The lower-dimensional tests on free resolutions of a point -/
namespace WeakUnits.Cells.Native
variable {B C : Type} {d directions : Nat} {S : Signature B d directions}
    {i : Fin directions} {a b c : B} {A : Layer S}
/-- The boundary with the stated source and target. -/ abbrev bd (u v : A.X a) : A.Ends := ⟨a,u,v⟩
/-- A pair of boundary products in a lower direction. -/ abbrev low (p : S.P i a b c) (r s : A.X a) (t u : A.X b) :
    A.next.P i (bd r s) (bd t u) (bd (A.op p r t) (A.op p s u)) := Layer.Join.low p r s t u
/-- Concatenation at the top available direction. -/ abbrev high (h : d < directions) (p q r : A.X a) :
    A.next.P ⟨d,h⟩ (bd p q) (bd q r) (bd p r) := Layer.Join.top (A := A) (i := ⟨d,h⟩) rfl p q r
namespace Slice
/-- One fixed boundary with no lower products. -/ def signature (d : Nat) : Signature Unit d directions :=
  ⟨fun _ _ _ _ => False, fun h => False.elim h, fun h => False.elim h, fun h => False.elim h,
   fun _ h => False.elim h⟩
/-- Select one fibre by its boundary. -/ def atWall (S : Signature B d directions) (a : B) : FaceMap (signature (directions := directions) d) S :=
  ⟨fun _ => a,fun h => False.elim h⟩
end Slice
end WeakUnits.Cells.Native
variable {width : Nat}
namespace WeakUnits.Cells.Native.Labels
section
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
/-- A single cell over each possible boundary. -/ def indiscrete (S : Signature B d width) : Layer S where
  X _ := Unit
  op _ _ _ := ()
  laws := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
/-- The one-object layer at depth d. -/ abbrev vertex (d : Nat) (width : Nat := 4) := indiscrete (Slice.signature (directions := width) d)
/-- Freely add one generator over each pair of parallel cells. -/ abbrev level (A : Layer S) := free A.next (fun _ => Unit)
/-- The point at a specified cell. -/ def selectObj (x : A.X a) : Step (Slice.atWall S a) (vertex d width) A := ⟨fun _ _ => x, fun p => False.elim p⟩
/-- The free arrows at the sole object of the walking point. -/ abbrev Words (d : Nat) (width : Nat := 4) := level (vertex d width)
/-- Freely generated faces between the arrows of the walking point. -/ abbrev Faces (d : Nat) (width : Nat := 4) := level (Words d width)
end Arrays.PointModel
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
    (h : d < width) (l : d+1 < width) (o : d+2 < width) := Adjacent K ⟨d,h⟩ rfl (adjacent2 Y Z l o)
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
end
namespace Arrays.PointModel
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
end Arrays.PointModel
namespace Arrays
variable {B : Type} {d : Nat} {S : Signature B d width} {a : B} {A : Layer S}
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
    (r : Choice2 j l p Y) : Prop := Binary.adjacent2 K Y j l (bd x x) (L.op (high h x x x) p p) p ∧
    (∀ y : A.X a, Binary.left2 j l (b := ()) (high h x x y) r.cells) ∧
    ∀ y : A.X a, Binary.right2 j l (b := ()) (high h y x x) r.cells
/-- Existence at each object of a candidate unit with a passing two-dimensional selector. -/ def Test (h : d < width) (j : d+1 < width) (l : d+2 < width) (Y : Layer K.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ t : Choice2 j l p Y, Algebraic h j l p t
end AtTwo
namespace AtThree
/-- Idempotence up to equivalence and both actions of a three-dimensional selector are DK. -/ def Algebraic (h : d < width) (j : d+1 < width) (l : d+2 < width) (o : d+3 < width) (p : Cells.Hom L x x)
    (r : Choice3 j l o p Z) : Prop := Binary.adjacent3 K Y Z j l o (bd x x) (L.op (high h x x x) p p) p ∧
    (∀ y : A.X a, Binary.left3 j l o (b := ()) (high h x x y) r.cells) ∧
    ∀ y : A.X a, Binary.right3 j l o (b := ()) (high h y x x) r.cells
/-- Existence at each object of a candidate unit with a passing three-dimensional selector. -/ def Test (h : d < width) (j : d+1 < width) (l : d+2 < width) (o : d+3 < width) (Z : Layer Y.next) : Prop :=
  ∀ a (x : A.X a), ∃ p : Cells.Hom L x x, ∃ t : Choice3 j l o p Z, Algebraic h j l o p t
end AtThree
end Arrays
end WeakUnits.Cells.Native.Labels
namespace WeakUnits.Cells.Native.FourNerve
open Labels.Arrays
/-! ## The four weak unit tests with compatibility under lower products -/
/-- The unit conditions of §14 at all depths, including closure under lower products. Witnesses are existential. -/ structure Intrinsic (U : Four.{0}) : Prop where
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
/-- An ordinary category with specified arrows to invert. -/ structure Relative extends Category.{u,v} where
  weak : ∀ {a b}, Hom a b → Prop
/-- A functor preserving the arrows to invert. -/ structure RelFun (C : Relative.{u,v}) (D : Relative.{w,z})
    extends Fun C.toCategory D.toCategory where
  weak : ∀ {a b} (f : C.Hom a b), C.weak f → D.weak (map f)
section
variable {C : Relative.{u,v}} {D : Relative.{w,z}}
/-- The identity relative functor. -/ def RelFun.identity (C : Relative) : RelFun C C := ⟨⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl⟩, fun _ w => w⟩
/-- Relative functor composition in execution order. -/ def RelFun.follow {E : Relative} (F : RelFun C D) (G : RelFun D E) : RelFun C E :=
  ⟨⟨fun x => G.obj (F.obj x), fun f => G.map (F.map f),
    fun x => by rw [F.one,G.one], fun f g => by rw [F.mul,G.mul]⟩,
    fun f h => G.weak _ (F.weak f h)⟩
end
variable {C D E : Relative.{1,0}} {I : Relative.{u,v}}
noncomputable section
/-- A natural transformation whose components are weak equivalences. -/ structure Change (u v : RelFun I C) where
  val : ∀ x, C.Hom (u.obj x) (v.obj x)
  weak : ∀ x, C.weak (val x)
  natural : ∀ {x y} (f : I.Hom x y), C.mul (u.map f) (val y) = C.mul (val x) (v.map f)
/-- The equivalence relation generated by objectwise weak natural transformations. -/ inductive Zigzag : RelFun I C → RelFun I C → Prop
  | step {u v} : Change u v → Zigzag u v
  | refl (u) : Zigzag u u
  | rev {u v} : Zigzag u v → Zigzag v u
  | join {u v w} : Zigzag u v → Zigzag v w → Zigzag u w
/-- Every small relative diagram is joined to its image by a zigzag. -/ def OnDiagrams (F : RelFun C C) : Prop := ∀ (I : Relative.{0,0}) (u : RelFun I C), Zigzag u (u.follow F)
/-- The source composite fixes small diagrams up to zigzag. The target composite is joined to the identity as a functor. -/ def DiagramInverses (F : RelFun C D) (G : RelFun D C) : Prop := OnDiagrams (F.follow G) ∧ Zigzag (.identity D) (G.follow F)
end
end WeakUnits.Ordinary
namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative)
open Native.FourNerve StrictMap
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
/-! ## Simplicial homotopy and the mapping test for weak equivalences -/
namespace WeakUnits.Pasting
/-- An order-preserving map of finite nonempty ordinals [m] → [n]. -/ structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n k l : Nat}
/-- The identity ordinal map. -/ def ident (m : Nat) : Arrow m m := ⟨fun i _ => i, fun _ hi => hi, fun _ _ _ _ h => h⟩
/-- Compose ordinal maps in execution order. -/ def comp (f : Arrow m n) (g : Arrow n k) : Arrow m k :=
  ⟨fun i h => g.atV _ (f.bound i h), fun i h => g.bound _ (f.bound i h),
   fun i j hi hj h => g.mono _ _ _ _ (f.mono i j hi hj h)⟩
/-- Image of the initial vertex. -/ def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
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
/-- Partial maps agree if they agree simplex by simplex. -/ theorem PartialMap.ext {f g : PartialMap A Z}
    (e : ∀ {m} (x : X.obj m) (h : A.has x), f.val x h = g.val x h) : f = g := by
  cases f; cases g; dsimp at e
  cases funext fun m => funext fun x => funext (@e m x)
  rfl
variable {X Y K L P D : Simp} {A B C : Sub X} {U V : Sub Y}
/-- Postcompose on the same domain. -/ def PartialMap.post (f : PartialMap A K) (p : Map K L) : PartialMap A L :=
  ⟨fun x h => p.app (f.val x h), fun b x h => by rw [f.natural, p.natural]⟩
/-- Restrict the domain of a partial map. -/ def PartialMap.restr (f : PartialMap B K) (h : Below A B) : PartialMap A K :=
  ⟨fun x a => f.val x (h x a), fun b x hx => f.natural b x (h x hx)⟩
/-- Every square against the given inclusion has a diagonal filler. -/ def Lifts (p : Map K L) (h : Below A B) : Prop :=
  ∀ (a : PartialMap A K) (b : PartialMap B L), a.post p = b.restr h →
    ∃ s : PartialMap B K, s.restr h = a ∧ s.post p = b
/-- The right lifting property against all inclusions of simplicial subsets. -/ def TrivialFibration {X Y : Simp} (p : Map X Y) :=
  ∀ {Z : Simp} {U V : Sub Z} (u : Below U V), Lifts p u
/-- Compose simplicial maps in execution order. -/ def Map.thenMap (f : Map X Y) (g : Map Y K) : Map X K :=
  ⟨fun x => g.app (f.app x), fun b x => by rw [f.natural, g.natural]⟩
/-- The identity simplicial map. -/ def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩
/-- The constant n-simplex at the chosen endpoint of the interval. -/ def Cylinder.const (i : Fin 2) (n : Nat) : Arrow n 1 :=
  ⟨fun _ _ => i, fun _ _ => Nat.le_of_lt_succ i.isLt, fun _ _ _ _ _ => Nat.le_refl _⟩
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
/-- The constant simplicial set on D. -/ def discrete (D : Type) : Simp := ⟨fun _ => D, fun _ => id, fun _ => rfl, fun _ _ _ => rfl⟩
/-- The standard simplex Δ[n]. -/ def simplex (n : Nat) : Simp := ⟨fun m => Arrow m n, fun f g => f.comp g, fun _ => rfl, fun _ _ _ => rfl⟩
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
/-- The degreewise product of simplicial sets. -/ def times (K L : Simp) : Simp :=
  ⟨fun n => K.obj n × L.obj n, fun u t => (K.act u t.1,L.act u t.2),
   fun t => Prod.ext (K.ident t.1) (L.ident t.2),
   fun u v t => Prod.ext (K.comp u v t.1) (L.comp u v t.2)⟩
/-- The identity transformation of a presheaf. -/ def Transform.id (X : Pre C) : Transform X X := ⟨fun x => Pasting.identity (X.obj x),fun _ _ => rfl⟩
/-- Composition of presheaf maps. -/ def Transform.thenMap {F G K : Pre C} (a : Transform F G) (b : Transform G K) : Transform F K where
  val x := (a.val x).thenMap (b.val x)
  natural := by
    intro x y n f t
    exact (congrArg (fun z => (b.val x).app z) (a.natural f t)).trans (b.natural f _)
/-- Maps to the presheaf extend along monomorphisms satisfying P at each shape. -/ def InjectiveFor (P : ∀ {K L : Simp}, Map K L → Prop) (X : Pre C) : Prop :=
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
/-- The cylinder over a simplicial subset. -/ def line (U : Sub K) : Sub (slab K) := ⟨fun t => U.has t.1, fun u _ h => U.stable u h⟩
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
/-- The Kan condition expressed by extension from either end of every subcylinder. -/ def CylinderKan (X : Simp) : Prop := ∀ {K : Simp} {U V : Sub K} (i : Fin 2) (u : Below U V), ExtendAt X i u
/-- Precomposition induces homotopy equivalences of mapping spaces into all Kan targets. -/ def WeakMap (f : Map X Y) : Prop := ∀ {K}, CylinderKan K → HEquiv (Functions.pre f K)
/-- Connection of vertices by a finite zigzag of edges. -/ inductive ConnectedBy (X : Simp) : X.obj 0 → X.obj 0 → Prop
  | edge (z : X.obj 1) : ConnectedBy X (X.act (Cylinder.const 0 0) z) (X.act (Cylinder.const 1 0) z)
  | rev {x y} : ConnectedBy X x y → ConnectedBy X y x
  | join {x y z} : ConnectedBy X x y → ConnectedBy X y z → ConnectedBy X x z
/-- The image meets the component of the given vertex. -/ def Meets (d : Map X Y) (y : Y.obj 0) : Prop := ∃ x, ConnectedBy Y (d.app x) y
/-- For each family landing in components met by d, applying r then d preserves its homotopy class. -/ def IdentityFamilies (d : Map X Y) (r : Map Y X) : Prop :=
  ∀ {Z : Simp} (g : Map Z Y), (∀ z : Z.obj 0, Meets d (g.app z)) →
    Homotopic ((g.thenMap r).thenMap d) g
namespace Graph
/-- The unique ordinal map to [0]. -/ def collapse (m : Nat) : Arrow m 0 := ⟨fun _ _ => 0, fun _ _ => Nat.le_refl _, fun _ _ _ _ _ => Nat.le_refl _⟩
end Graph
end WeakUnits.Pasting
namespace WeakUnits.Theta
open Pasting
/-! ## The iterated wreath category, with one inner arrow per crossed slot -/
/-- A string of suspensions labelled by objects of the inner category. -/ structure Shape (C : Cat) where
  len : Nat
  slot : Fin len → C.Obj
variable {C : Cat} {m n k : Nat}
/-- The image of the source interval i traverses the target interval j. -/ def Cross (f : Arrow m n) (i : Fin m) (j : Fin n) : Prop :=
  f.atV i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧ j.val < f.atV (i.val + 1) i.isLt
/-- The identity map crosses only matching slots. -/ theorem cross_id {i j : Fin m} (h : Cross (Arrow.ident m) i j) : i = j :=
  Fin.ext (Nat.le_antisymm h.1 (Nat.le_of_lt_succ h.2))
/-- The identity map crosses each slot. -/ theorem self (i : Fin m) : Cross (Arrow.ident m) i i := ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
/-- A target interval has at most one crossing source interval. -/ theorem same_slot {f : Arrow m n} {i i' : Fin m} {j : Fin n}
    (a : Cross f i j) (b : Cross f i' j) : i = i' := by
  have bound {r s} (h : Cross f r j) (k : Cross f s j) : s.val ≤ r.val := by
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_lt_of_ge (Nat.le_trans (f.mono _ _ _ _ lt) k.1) h.2
  exact Fin.ext (Nat.le_antisymm (bound b a) (bound a b))
/-- Crossings are preserved by composition. -/ theorem compose_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {j : Fin n} {l : Fin k}
    (a : Cross f i j) (b : Cross g j l) : Cross (f.comp g) i l :=
  ⟨Nat.le_trans (g.mono _ _ _ _ a.1) b.1,
    Nat.lt_of_lt_of_le b.2 (g.mono _ _ _ _ a.2)⟩
/-- A target slot crossed by a long interval is crossed by some constituent interval. -/ theorem slot_exists {g : Arrow n k} (l : Fin k) (p q : Nat)
    (hp : p ≤ n) (hq : q ≤ n) (lo : g.atV p hp ≤ l.val) (hi : l.val < g.atV q hq) :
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
/-- A crossing for a composite factors through an intermediate slot. -/ theorem split_cross {f : Arrow m n} {g : Arrow n k} {i : Fin m} {l : Fin k}
    (h : Cross (f.comp g) i l) : ∃ j, Cross f i j ∧ Cross g j l := by
  obtain ⟨j,a,b,c⟩ := slot_exists (g := g) l _ _ (f.bound _ (Nat.le_of_lt i.isLt))
    (f.bound _ i.isLt) h.1 h.2
  exact ⟨j,⟨a,b⟩,c⟩
/-- A wreath morphism is an ordinal map with one inner map per crossing. -/ structure Hom (X Y : Shape C) where
  outer : Arrow X.len Y.len
  inner : ∀ i j, Cross outer i j → C.hom (X.slot i) (Y.slot j)
variable {X Y Z T : Shape C}
/-- The outer map and its inner components determine a wreath morphism. -/ theorem Hom.ext {f g : Hom X Y} (eq : f.outer = g.outer)
    (h : ∀ i j a b, f.inner i j a = g.inner i j b) : f = g := by
  cases f
  cases g
  dsimp at eq h
  subst_vars
  cases funext fun i => funext fun j => funext fun e => h i j e e
  rfl
/-- The identity wreath morphism. -/ def unit (X : Shape C) : Hom X X := ⟨Arrow.ident _, fun i _ h => (cross_id h) ▸ C.unit (X.slot i)⟩
/-- Compose inner arrows at the unique intermediate slot. -/ noncomputable def mul (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  outer := f.outer.comp g.outer
  inner i k h :=
    let j := Classical.choose (split_cross h)
    let pair := Classical.choose_spec (split_cross h)
    C.mul (f.inner i j pair.1) (g.inner j k pair.2)
/-- Each component of a composite is the product of its two crossing components. -/ theorem component (f : Hom X Y) (g : Hom Y Z) (i j k)
    (a : Cross f.outer i j) (b : Cross g.outer j k) (h : Cross (mul f g).outer i k) :
    (mul f g).inner i k h = C.mul (f.inner i j a) (g.inner j k b) := by
  have same (j' : Fin Y.len) (a' : Cross f.outer i j') (b' : Cross g.outer j' k) :
      C.mul (f.inner i j' a') (g.inner j' k b') = C.mul (f.inner i j a) (g.inner j k b) := by
    obtain rfl := same_slot b' b
    rfl
  exact same _ (Classical.choose_spec (split_cross h)).1 (Classical.choose_spec (split_cross h)).2
/-- The identity on the source is a left unit. -/ theorem left (f : Hom X Y) : mul (unit X) f = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i i j (self i) b a).trans (C.left _)
/-- The identity on the target is a right unit. -/ theorem right (f : Hom X Y) : mul f (unit Y) = f := by
  refine Hom.ext rfl ?_
  intro i j a b
  exact (component _ _ i j j b (self j) a).trans (C.right _)
/-- Wreath composition is associative. -/ theorem assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z T) : mul (mul f g) h = mul f (mul g h) := by
  refine Hom.ext rfl ?_
  intro i l a b
  obtain ⟨k,fgi,hk⟩ := split_cross (f := f.outer.comp g.outer) (g := h.outer) a
  obtain ⟨j,fi,gj⟩ := split_cross fgi
  erw [component _ _ _ _ _ fgi hk, component _ _ _ _ _ fi gj,
    component f (mul g h) _ _ _ fi (compose_cross gj hk), component g h _ _ _ gj hk]
  exact C.assoc _ _ _
/-- The horizontal m-string with terminal labels. -/ def horizontal (C : Cat) (m : Nat) : Shape C := ⟨m,fun _ => C.pt⟩
/-- Map to a horizontal string by the given ordinal map. -/ def lift (X : Shape C) (f : Arrow X.len m) : Hom X (horizontal C m) := ⟨f,fun i _ _ => C.last (X.slot i)⟩
/-- Terminality forces all components of a map into a horizontal string. -/ theorem lift_unique (f : Hom X (horizontal C m)) : f = lift X f.outer :=
  Hom.ext rfl (fun _ _ a _ => C.unique (f.inner _ _ a))
/-- The ordinal map determines an arrow into a horizontal string. -/ theorem horizontal_ext {f g : Hom X (horizontal C m)} (h : f.outer = g.outer) : f = g :=
  (lift_unique f).trans ((congrArg (lift X) h).trans (lift_unique g).symm)
/-- The wreath product of the simplex category with C. -/ noncomputable def wreath (C : Cat) : Cat :=
  ⟨Shape C, Hom, unit, mul, left, right, assoc, horizontal C 0,
    fun X => lift X (Graph.collapse _), fun f => horizontal_ext
      (Arrow.ext fun i h => Nat.eq_zero_of_le_zero (f.outer.bound i h))⟩
/-- The terminal category Θ₀. -/ def base : Cat :=
  ⟨Unit, fun _ _ => Unit, fun _ => (), fun _ _ => (), fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
   (), fun _ => (), fun _ => rfl⟩
/-- The iterated wreath category Θₙ. -/ noncomputable def theta : Nat → Cat
  | 0 => base
  | n+1 => wreath (theta n)
namespace Collapse.Wreath
/-- A one-slot string labelled by the given object. -/ def susp (x : C.Obj) : Shape C := ⟨1,fun _ => x⟩
end Collapse.Wreath
namespace Strings
open Collapse.Wreath
variable {x y z : C.Obj}
/-- The empty string, or object globe. -/ abbrev pt (C : Cat) := horizontal C 0
/-- The point selecting vertex i of a string. -/ def vertex (X : Shape C) (i : Nat) (hi : i ≤ X.len) : Hom (pt C) X :=
  ⟨⟨fun _ _ => i,fun _ _ => hi,fun _ _ _ _ _ => Nat.le_refl _⟩,fun j => Fin.elim0 j⟩
/-- A map out of the point is determined by its vertex. -/ theorem point_one {p q : Hom (pt C) X} (h : p.outer.first = q.outer.first) : p = q := by
  refine Hom.ext (Arrow.ext ?_) (fun i => Fin.elim0 i)
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact h
/-- The initial endpoint of a suspension. -/ def source (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 0 (Nat.zero_le _)
/-- The final endpoint of a suspension. -/ def target (x : C.Obj) : Hom (pt C) (susp x) := vertex _ 1 (Nat.le_refl _)
/-- Suspend an arrow while fixing both endpoints. -/ def up (f : C.hom x y) : Hom (susp x) (susp y) := ⟨Arrow.ident 1,fun _ _ _ => f⟩
/-- Suspension preserves identity maps. -/ theorem up_unit (x : C.Obj) : up (C.unit x) = unit (susp x) := by
  refine Hom.ext rfl ?_
  intro i j h _
  obtain rfl := cross_id h
  rfl
/-- Suspension preserves compositions. -/ theorem up_mul (f : C.hom x y) (g : C.hom y z) : mul (up f) (up g) = up (C.mul f g) := by
  refine Hom.ext rfl ?_
  intro i j h k
  obtain rfl := cross_id k
  exact component (up f) (up g) i i i (self i) (self i) h
end Strings
end WeakUnits.Theta
/-! ## The lifting test for restriction along a union of representables -/
namespace WeakUnits.Theta.Site
/-- A contravariant diagram of sets. -/ structure SetPre (C : Cat) where
  obj : C.Obj → Type
  res : ∀ {x y}, C.hom x y → obj y → obj x
  ident : ∀ {x} (t : obj x), res (C.unit x) t = t
  comp : ∀ {x y z} (f : C.hom x y) (g : C.hom y z) (t : obj z),
    res f (res g t) = res (C.mul f g) t
variable {C : Cat} {X Y K L : SetPre C}
/-- The presheaf represented by x. -/ def yo {C : Cat} (x : C.Obj) : SetPre C :=
  ⟨fun y => C.hom y x, C.mul, C.left, fun f g t => (C.assoc f g t).symm⟩
/-- A map of set-valued presheaves. -/ structure NatMap (X Y : SetPre C) where
  app : ∀ {x}, X.obj x → Y.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y), app (X.res f s) = Y.res f (app s)
/-- A family of sections closed under restriction. -/ structure Part (X : SetPre C) where
  has : ∀ {x}, X.obj x → Prop
  stable : ∀ {x y} (f : C.hom x y) {s : X.obj y}, has s → has (X.res f s)
/-- The entire presheaf as a subpresheaf. -/ def full (X : SetPre C) : Part X := ⟨fun _ => True, fun _ _ _ => trivial⟩
/-- Inclusion of subpresheaves. -/ def Below (A B : Part X) : Prop := ∀ {x} (s : X.obj x), A.has s → B.has s
variable {A B D : Part X}
/-- A natural labelling on a specified subpresheaf. -/ structure Label (A : Part X) (K : SetPre C) where
  val : ∀ {x} (s : X.obj x), A.has s → K.obj x
  natural : ∀ {x y} (f : C.hom x y) (s : X.obj y) (h : A.has s),
    val (X.res f s) (A.stable f h) = K.res f (val s h)
namespace Label
/-- Apply a map to all labels. -/ def post (a : Label A K) (p : NatMap K L) : Label A L :=
  ⟨fun x h => p.app (a.val x h), fun f x h => by rw [a.natural,p.natural]⟩
/-- Restrict a labelling along an inclusion. -/ def restr (b : Label B K) (h : Below A B) : Label A K :=
  ⟨fun x e => b.val x (h x e), fun f x e => b.natural f _ (h x e)⟩
end Label
/-- The right lifting property against a subpresheaf inclusion. -/ def Lifts (p : NatMap K L) (h : Below A B) : Prop :=
  ∀ (a : Label A K) (b : Label B L), a.post p = b.restr h →
    ∃ s : Label B K, s.restr h = a ∧ s.post p = b
variable {Y₀ : Pasting.Simp} {U V : Pasting.Sub Y₀}
/-- The presheaf of maps from a fixed simplicial subset into each value of T. -/ def power (T : Pre C) (V : Pasting.Sub Y₀) : SetPre C :=
  ⟨fun x => Pasting.PartialMap V (T.obj x), fun f s => s.post (T.act f),
   fun _ => Pasting.PartialMap.ext fun _ _ => T.ident _,
   fun f g _ => Pasting.PartialMap.ext fun _ _ => T.comp f g _⟩
/-- Restriction of simplicial maps along a parameter inclusion. -/ def test (T : Pre C) (u : Pasting.Below U V) : NatMap (power T V) (power T U) :=
  ⟨fun s => Pasting.PartialMap.restr s u, fun _ _ => rfl⟩
/-- The inclusion A ⊆ B induces a trivial fibration on maps into T. -/ def Exact (T : Pre C) (A B : Part X) : Prop :=
  ∃ h : Below A B, ∀ {Y : Pasting.Simp} {U V : Pasting.Sub Y} (u : Pasting.Below U V),
    Lifts (test T u) h
end WeakUnits.Theta.Site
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
end WeakUnits.Theta
namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}
/-! ## Inert globes, horizontal completeness on each suspension, and top fibres -/
/-- The globes and the inert arrows in a category of shapes. -/ structure Cells (C : Cat) where
  disk : C.Obj → Prop
  inert : ∀ {x y}, C.hom x y → Prop
/-- In a wreath product globes are points or suspended globes. Inert maps include consecutive slots by inner inert maps. -/ def step (s : Cells C) : Cells (wreath C) where
  disk x := x.len ≤ 1 ∧ ∀ i, s.disk (x.slot i)
  inert f := (∀ i h, f.outer.atV i h = f.outer.first + i) ∧
    ∀ i j h, s.inert (f.inner i j h)
/-- The recursive globes and inert arrows of Θₙ. -/ def cells : (n : Nat) → Cells (theta n) :=
  Nat.rec (motive := fun n => Cells (theta n)) ⟨fun _ => True,fun _ => True⟩
    (fun _ s => step s)
/-- A section of the Segal core factors through an inert globe. -/ def Core (z : (theta n).Obj) (A : Part (yo z)) : Prop :=
  ∀ {x} (f : (theta n).hom x z), A.has f ↔
    ∃ y, ∃ a : (theta n).hom x y, ∃ b : (theta n).hom y z,
      (cells n).disk y ∧ (cells n).inert b ∧ (theta n).mul a b = f
/-- Injective fibrancy and the Segal condition tested by every core inclusion. -/ def Segal (T : Pre (theta n)) : Prop := InjectiveFor WeakMap T ∧ ∀ z A, Core z A → Exact T A (full _)
open Strings Collapse.Wreath
variable {X : Pre (wreath C)} {m : Nat}
/-- The edge from i to the last vertex. -/ def axisLast (i j : Nat) (h : i ≤ j) : Arrow 1 j := endpoints i j h (Nat.le_refl j)
/-- Apply an ordinal operator on the horizontal axis. -/ def face (X : Pre (wreath C)) (f : Arrow m n) :
    Map (X.obj (horizontal C n)) (X.obj (horizontal C m)) := X.act (lift (horizontal C m) f)
/-- On identity components degeneracy inverts the source up to homotopy. In a triple, identity components on 02 and 13 force one on 12. -/ def Axis (X : Pre (wreath C)) : Prop :=
  let d := face X (Graph.collapse 1)
  IdentityFamilies d (face X (Arrow.pick (0 : Fin 2))) ∧
  ∀ t : (X.obj (horizontal C 3)).obj 0,
    Meets d ((face X (endpoints 0 2 (Nat.le.step (Nat.le_succ 0)) (Nat.le_succ _))).app t) →
    Meets d ((face X (axisLast 1 3 (Nat.le.step (Nat.le_succ _)))).app t) →
    Meets d ((face X (endpoints 1 2 (Nat.le_succ _) (Nat.le_succ _))).app t)
/-- Restriction of a presheaf along suspension. -/ def inner (X : Pre (wreath C)) : Pre C where
  obj x := X.obj (susp x)
  act f := X.act (up f)
  ident {x _} t := by rw [up_unit]; exact X.ident t
  comp f g t := (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (up_mul f g))
/-- Horizontal completeness in every successively suspended direction. -/ def Axes : (n : Nat) → Pre (theta n) → Prop
  | 0, _ => True
  | n+1, T => Axis (C := theta n) T ∧ Axes n (inner T)
/-- Vertices of the object space. -/ abbrev Objects (X : Pre (wreath C)) := (X.obj (pt C)).obj 0
/-- The simplicial fibre on a suspension with both endpoints fixed. -/ def fibre (X : Pre (wreath C)) (a b : Objects X) (x : C.Obj) : Simp where
  obj m := {v : (X.obj (susp x)).obj m //
    (X.act (source x)).app v = (X.obj (pt C)).act (Graph.collapse m) a ∧
    (X.act (target x)).app v = (X.obj (pt C)).act (Graph.collapse m) b}
  act u v := ⟨(X.obj (susp x)).act u v.val,
    ((X.act (source x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.1).trans ((X.obj (pt C)).comp u _ a)),
    ((X.act (target x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.2).trans ((X.obj (pt C)).comp u _ b))⟩
  ident v := Subtype.ext ((X.obj (susp x)).ident v.val)
  comp u w v := Subtype.ext ((X.obj (susp x)).comp u w v.val)
/-- Restriction along a suspended map leaves both endpoints fixed. -/ theorem fixed {x y : C.Obj} (X : Pre (wreath C)) (f : C.hom x y) (i : Nat) (h : i ≤ 1)
    (t : (X.obj (susp y)).obj m) :
    (X.act (vertex (susp x) i h)).app ((X.act (up f)).app t) =
      (X.act (vertex (susp y) i h)).app t :=
  (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (point_one rfl))
/-- The hom presheaf between the chosen objects. -/ def hom (X : Pre (wreath C)) (a b : Objects X) : Pre C where
  obj := fibre X a b
  act f := {
    app := fun t => ⟨(X.act (up f)).app t.val,
      (fixed X f 0 (Nat.le_succ _) t.val).trans t.property.1,
      (fixed X f 1 (Nat.le_of_eq rfl) t.val).trans t.property.2⟩
    natural := fun u t => Subtype.ext ((X.act (up f)).natural u t.val) }
  ident t := Subtype.ext ((inner X).ident t.val)
  comp f g t := Subtype.ext ((inner X).comp f g t.val)
/-- Every iterated top hom is homotopy equivalent to a discrete space. -/ def Top : (n : Nat) → Pre (theta n) → Prop :=
  Nat.rec (motive := fun n => Pre (theta n) → Prop)
    (fun T => ∃ (D : Type) (p : Map (T.obj ()) (discrete D)), HEquiv p)
    (fun n recTop T => ∀ a b : Objects (C := theta n) T, recTop (hom T a b))
/-- Complete Segal Θₙ-spaces with 0-truncated top homs. -/ def Models (T : Pre (theta n)) : Prop := Segal T ∧ Axes n T ∧ Top n T
end
end WeakUnits.Theta.Direct
namespace WeakUnits.Theta.Positive.Rect.Direct
open Ordinary (Relative)
open Pasting (WeakMap)
noncomputable section
variable {C : Cat}
/-- The full relative category of presheaves satisfying P, with objectwise weak equivalences. -/ def category (P : Pre C → Prop) : Relative.{1,0} where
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
/-- A functor preserves and reflects weak equivalences. -/ def DetectsWeak {C D : Relative.{1,0}} (F : RelFun C D) : Prop :=
  ∀ {X Y} (f : C.Hom X Y), D.weak (F.map f) ↔ C.weak f
end WeakUnits.Tamsamani
namespace WeakUnits.Theta.Direct
noncomputable section
open Positive Cells.Algebraic
open Ordinary (RelFun DiagramInverses)
open Tamsamani (DetectsWeak)
/-- The relative category presenting the weak n-categories in the paper. -/ def spaces (n : Nat) := Rect.Direct.category (C := theta n) Models
open Site
/-! ## Globular labels in the actual iterated hom fibres -/
open WeakUnits.Cells Collapse.Wreath
variable {B : Type} {d n : Nat} {S : Signature B d} {A : Layer S}
/-- Label each cell by a vertex in its assigned fibre. -/ abbrev Names (A : Layer S) (Y : B → Pre (theta n)) :=
  ∀ b, A.X b → ((Y b).obj (theta n).pt).obj 0
/-- Labels induce bijections from cell classes to connected components over each boundary. -/ def Reads {Y : B → Pre (theta n)} (R : Parallel A) (l : Names A Y) :=
  ∀ b, StrictMap.OnFibre (l b) (R b) (Pasting.ConnectedBy _)
/-- The hom between the labels of the two faces. -/ def rooms {Y : B → Pre (theta (n+1))} (l : Names A Y) (b : A.Ends) : Pre (theta n) :=
  hom (C := theta n) (Y b.wall) (l _ b.src) (l _ b.tgt)
/-- Labels in dimensions zero through four identifying classes with components in the corresponding iterated homs. -/ structure GlobeLabels (U : Four.{0}) (X : Pre (theta 4)) where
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
/-- The five globular labellings commute with all strict unit-preserving maps. -/ def Labelled (F : RelFun source (spaces 4)) :=
  ∃ L : ∀ X : source.Obj, GlobeLabels X.val (F.obj X).val, ∀ {X Y : source.Obj} (f : source.Hom X Y),
    let g := (F.map f).val
    (∀ x : X.val.O, (g (theta 4).pt).app ((L X).l₀ .unit x) = (L Y).l₀ .unit (f.val.obj x)) ∧
    (∀ b x, (g (susp (theta 3).pt)).app ((L X).l₁ b x).val = ((L Y).l₁ _ (f.val.one.val b x)).val) ∧
    (∀ b x, (g (susp (susp (theta 2).pt))).app ((L X).l₂ b x).val.val =
      ((L Y).l₂ _ (f.val.two.val b x)).val.val) ∧
    (∀ b x, (g (susp (susp (susp (theta 1).pt)))).app ((L X).l₃ b x).val.val.val =
      ((L Y).l₃ _ (f.val.three.val b x)).val.val.val) ∧
    ∀ b x, (g (susp (susp (susp (susp (theta 0).pt))))).app ((L X).l₄ b x).val.val.val.val =
      ((L Y).l₄ _ (f.val.four.val b x)).val.val.val.val
/-- A single cylinder homotopy, natural in every shape. -/
def Interval {C : Cat} {X Y : Pre C} (p q : Transform X Y) :=
  ∃ H : ∀ x, Pasting.Homotopy (p.val x) (q.val x),
    ∀ {x y m} (f : C.hom x y) (t : (X.obj y).obj m) (u : Pasting.Arrow m 1),
      (H x).run ((X.act f).app t) u = (Y.act f).app ((H y).run t u)
/-! ## A single pair of functors for the two main conclusions -/
/-- One labelled realization and section represent every object and compare weak equivalences between small diagrams. -/ theorem strict_theta :
    ∃ (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source),
      Labelled F ∧ DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧
      (∀ (I : Ordinary.Relative.{0,0}) (A B : RelFun I source),
        Ordinary.Zigzag (A.follow F) (B.follow F) ↔ ∃ M : RelFun I source,
          Nonempty (Ordinary.Change M A) ∧ Nonempty (Ordinary.Change M B)) ∧
      ∃ (p : ∀ X, (spaces 4).Hom (F.obj (G.obj X)) X)
        (q : ∀ X, (spaces 4).Hom X (F.obj (G.obj X))),
        (∀ X, (spaces 4).weak (p X) ∧ (spaces 4).weak (q X)) ∧
        (∀ X, Interval ((p X).thenMap (q X)) (Transform.id _) ∧
          Interval ((q X).thenMap (p X)) (Transform.id _)) ∧
        ∀ {X Y} (f : (spaces 4).Hom X Y),
          Interval ((F.map (G.map f)).thenMap (p Y)) ((p X).thenMap f) ∧
          Interval (f.thenMap (q Y)) ((q X).thenMap (F.map (G.map f))) := by sorry
/-- The realization of the section and the identity admit a common natural resolution by objectwise trivial fibrations. -/ theorem lemma_13_1 : ∃ (F : RelFun source (spaces 4)) (Q : RelFun (spaces 4) source),
    Labelled F ∧ DetectsWeak F ∧ DetectsWeak Q ∧ ∃ (H : RelFun (spaces 4) (spaces 4))
      (p : Ordinary.Change H (Q.follow F)) (q : Ordinary.Change H (.identity (spaces 4))),
      (∀ X t, Pasting.TrivialFibration ((p.val X).val t)) ∧
      ∀ X t, Pasting.TrivialFibration ((q.val X).val t) := by sorry
end
end WeakUnits.Theta.Direct
