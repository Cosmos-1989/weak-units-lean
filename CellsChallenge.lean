module
public import Std

@[expose] public section

/-!
# Free resolutions and detection on recursively defined classes
The target already has strict compositions. This statement does not
identify the recursive comparison with geometric realization.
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

/-- Every admissible direction lies below the next dimension. -/
theorem bound {i a b c} (p : A.Join i a b c) : i.val < d+1 := by
  cases p with
  | low p => exact Nat.lt_succ_of_lt (S.below p)
  | top h => exact Nat.lt_succ_of_le (Nat.le_of_eq h)

/-- Two composable boundaries have a unique composite boundary. -/
theorem unique {i a b c f} (p : A.Join i a b c) (q : A.Join i a b f) : c = f := by
  cases p with
  | low p =>
    cases q with
    | low q => cases S.unique p q; rfl
    | top h => exact (Nat.ne_of_lt (S.below p) h).elim
  | top h =>
    cases q with
    | low q => exact (Nat.ne_of_lt (S.below q) h).elim
    | top => rfl

/-- A composable triple of boundaries admits both bracketings with the same result. -/
theorem triple {i a b c e f} (ab : A.Join i a b e) (bc : A.Join i b c f) :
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

/-- Both compositions of a matching rectangle produce the same boundary. -/
theorem rect {i j a b c e f g h l} (ij : i < j) (ab : A.Join j a b f)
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
/-- A lift over the boundary map, surjective separately at each
prescribed boundary. -/
structure Cover (Y : Layer T) where
  src : Layer S
  val : ∀ a, src.X a → Y.X (f.map a)
  mult : Preserves src (f.pull Y) val
  onto : ∀ a, Function.Surjective (val a)
variable {f} {Y : Layer T}
/-- Apply the comparison to both faces of a boundary. -/
def Cover.next (p : f.Cover Y) : FaceMap p.src.next Y.next where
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
variable (f) (Y)
/-- An inclusion of all labels with unique extension of every assignment into a layer. -/
def IsFree (p : f.Cover Y) : Prop :=
  ∃ g : ∀ a, Y.X (f.map a) → p.src.X a, (∀ a x, p.val a (g a x) = x) ∧
    ∀ (Z : Layer S) (l : ∀ a, Y.X (f.map a) → Z.X a),
    ∃ t : ∀ a, p.src.X a → Z.X a, Preserves p.src Z t ∧ (∀ a x, t a (g a x) = l a x) ∧
      ∀ r : ∀ a, p.src.X a → Z.X a, Preserves p.src Z r →
        (∀ a x, r a (g a x) = l a x) → r = t
end FaceMap
/-- Four actual degrees with the empty boundary underneath the objects.
The higher boundary indices retain all iterated faces. -/
structure Four where
  O : Type u
  one : Layer (objects O).next
  two : Layer one.next
  three : Layer two.next
  four : Layer three.next
/-- No change of objects in the resolution. -/
def sameObjects (X : Four) := FaceMap.ident (objects X.O).next
/-- The first comparison fixes all objects. Each subsequent one covers
both faces by the preceding map. -/
structure Resolution (X : Four) where
  p : (sameObjects X).Cover X.one
  q : p.next.Cover X.two
  r : q.next.Cover X.three
  t : r.next.Cover X.four
  paths : (sameObjects X).IsFree X.one p
  diagrams : p.next.IsFree X.two q
  replacements : q.next.IsFree X.three r
  faithful : ∀ a, Function.Injective (t.val a)
/-- The four layers of the resolving category. -/
def Resolution.source {X : Four} (R : Resolution X) : Four :=
  ⟨X.O,R.p.src,R.q.src,R.r.src,R.t.src⟩
/-- Existence without an identity hypothesis. -/
theorem resolution_exists (X : Four) : Nonempty (Resolution X) := by sorry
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

namespace FaceMap.Cover
variable {f : FaceMap S T} {U : Layer T} (p : f.Cover U)
/-- Reflection as well as preservation at a fixed boundary. -/
def Detects (R : Parallel p.src) (R' : Parallel U) : Prop :=
  ∀ a x y, R a x y ↔ R' (f.map a) (p.val a x) (p.val a y)
end FaceMap.Cover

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
/-- Existence of the recursively computed identity classes in every degree. -/
def IdentityClasses : Prop :=
  HasUnits A.one 0 rfl A.rel1 ∧ HasUnits A.two 1 rfl A.rel2 ∧
  HasUnits A.three 2 rfl A.rel3 ∧ HasUnits A.four 3 rfl A.equal4
end Four

namespace Resolution
/-- A free lower resolution of a strict target lifts identity classes
in each dimension and detects all the recursively defined relations. -/
theorem representation_on_classes (X : Four) (h : X.IdentityClasses) :
    ∃ P : Resolution X, P.source.IdentityClasses ∧
      P.p.Detects P.source.rel1 X.rel1 ∧ P.q.Detects P.source.rel2 X.rel2 ∧
      P.r.Detects P.source.rel3 X.rel3 ∧ P.t.Detects P.source.equal4 X.equal4 := by sorry
end Resolution
end WeakUnits.Cells

namespace WeakUnits.Cells
universe u
variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
variable {X : Layer S}
/-- Lower products of unit endomorphisms act as units on the product. -/
def CompatibleUnits (Y : Layer X.next) (i : Fin directions) (h : i.val = d) (R : Parallel Y) : Prop :=
  ∀ {j a b c} (p : S.P j a b c) (x : X.X a) (y : X.X b)
    (e : Hom Y x x) (f : Hom Y y y), Acts Y i h R e → Acts Y i h R f →
      Acts Y i h R (x := X.op p x y) (Y.op (.low p x x y y) e f)
/-- Identity classes exist and lower products preserve acting units. -/
structure Coherent (A : Four) : Prop where
  has : A.IdentityClasses
  inTwo : CompatibleUnits A.two 1 rfl A.rel2
  inThree : CompatibleUnits A.three 2 rfl A.rel3
  inFour : CompatibleUnits A.four 3 rfl A.equal4

/-- A product-preserving map of layers over a given map of boundaries. -/
structure Step (f : FaceMap S T) (X : Layer S) (Y : Layer T) where
  val : ∀ a, X.X a → Y.X (f.map a)
  mult : Preserves X (f.pull Y) val
namespace Step
variable {f : FaceMap S T} {X : Layer S} {Y : Layer T}
/-- The induced map on parallel pairs. -/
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
end Step
/-- A function as a map in degree zero. -/
def onObjects (f : B → C) : Step (FaceMap.ident initial) (objects B) (objects C) := ⟨fun _ => f,fun h => False.elim h⟩
/-! ## Strict maps and the recursive tests for preserving units and detecting equivalences -/
/-- A map on objects and cells preserving every boundary and product. -/
structure StrictMap (A B : Four) where
  obj : A.O → B.O
  one : Step (onObjects obj).next A.one B.one
  two : Step one.next A.two B.two
  three : Step two.next A.three B.three
  four : Step three.next A.four B.four
namespace StrictMap
variable {A B C : Four.{u}}
/-- The layer map carries each endomorphism acting as a unit to one acting as a unit. -/
def Keeps {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {b : FaceMap S T} {X : Layer S} {Y : Layer T}
    {U : Layer X.next} {V : Layer Y.next} (p : Step b X Y) (q : Step p.next U V)
    (i : Fin directions) (h : i.val = d) (R : Parallel U) (R' : Parallel V) : Prop :=
  ∀ a (x : X.X a) (e : Hom U x x), Acts U i h R e →
    Acts V i h R' (x := p.val a x) (q.val _ e)
/-- The four unit preservation tests for a strict functor. -/
structure Unital (f : StrictMap A B) : Prop where
  one : Keeps (onObjects f.obj) f.one 0 rfl A.rel1 B.rel1
  two : Keeps f.one f.two 1 rfl A.rel2 B.rel2
  three : Keeps f.two f.three 2 rfl A.rel3 B.rel3
  four : Keeps f.three f.four 3 rfl A.equal4 B.equal4

/-- For each object in each hom, some endomorphism has an image
acting as a two-sided unit. There is no condition on the chosen
endomorphism in the source. -/
def HasPreimage {B C : Type u} {d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {b : FaceMap S T} {X : Layer S} {Y : Layer T}
    {U : Layer X.next} {V : Layer Y.next} (p : Step b X Y) (q : Step p.next U V)
    (i : Fin w) (h : i.val = d) (R' : Parallel V) : Prop :=
  ∀ a (x : X.X a), ∃ s : Hom U x x, Acts V i h R' (x := p.val a x) (q.val _ s)

/-- Every image cell has an endomorphism preimage that acts as a unit in the target. -/
structure LocalUnits (f : StrictMap A B) : Prop where
  one : HasPreimage (onObjects f.obj) f.one 0 rfl B.rel1
  two : HasPreimage f.one f.two 1 rfl B.rel2
  three : HasPreimage f.two f.three 2 rfl B.rel3
  four : HasPreimage f.three f.four 3 rfl B.equal4

/-- The target has compatible units, and the source only needs identity classes. -/
theorem unit_preimages (f : StrictMap A B) (e : A.IdentityClasses) (c : Coherent B) :
    Unital f ↔ LocalUnits f := by sorry

end StrictMap
end WeakUnits.Cells

namespace WeakUnits.Cells
universe u
variable {B C E : Type u} {d directions : Nat} {S : Signature B d directions}
    {T : Signature C d directions} {U : Signature E d directions}
/-- Composition of changes of boundary. -/
def FaceMap.seq (f : FaceMap S T) (g : FaceMap T U) : FaceMap S U :=
  ⟨fun x => g.map (f.map x),fun h => g.joint (f.joint h)⟩

namespace Step
variable {f : FaceMap S T} {g : FaceMap T U} {X : Layer S} {Y : Layer T} {Z : Layer U}
/-- Compose layer maps and their boundary maps in order. -/
def seq (p : Step f X Y) (q : Step g Y Z) : Step (f.seq g) X Z where
  val a x := q.val _ (p.val a x)
  mult := by
    intro i a b c r x y
    exact (congrArg (q.val _) (p.mult r x y)).trans (q.mult (f.joint r) _ _)
end Step
namespace StrictMap
variable {A B C : Four.{u}}
/-- Strict functor composition in execution order. -/
def seq (p : StrictMap A B) (q : StrictMap B C) : StrictMap A C :=
  ⟨fun x => q.obj (p.obj x),p.one.seq q.one,p.two.seq q.two,
   p.three.seq q.three,p.four.seq q.four⟩
end StrictMap
end WeakUnits.Cells

namespace WeakUnits.Theta.Indexed
open Cells
/-- Surjectivity on objects and each fixed-boundary fibre through dimension three. -/
structure HitsLower {A K : Four.{0}} (f : StrictMap A K) : Prop where
  obj : Function.Surjective f.obj
  one : ∀ w, Function.Surjective (f.one.val w)
  two : ∀ w, Function.Surjective (f.two.val w)
  three : ∀ w, Function.Surjective (f.three.val w)

/-- Surjectivity below dimension four with bijective four-cell fibres. -/
structure CoversAll {A V : Four.{0}} (f : StrictMap A V) : Prop extends HitsLower f where
  four : ∀ w, Function.Injective (f.four.val w) ∧ Function.Surjective (f.four.val w)
end WeakUnits.Theta.Indexed

namespace WeakUnits.Cells.StrictMap
open Theta.Indexed (CoversAll)
variable {A B C : Four.{0}}

/-- A strict pullback along a cover exists with the stated unit tests, and its base change is a cover. -/
theorem pullback_cover (p : StrictMap A C) (q : StrictMap B C)
    (k : Unital p) (h : CoversAll q) :
    ∃ T : Four.{0}, ∃ (u : StrictMap T A) (v : StrictMap T B),
      u.seq p = v.seq q ∧ CoversAll u ∧ Unital u ∧ Unital v ∧
      (CoversAll p → CoversAll v) ∧
      ∀ (D : Four.{0}) (a : StrictMap D A) (b : StrictMap D B),
        a.seq p = b.seq q → ∃ f : StrictMap D T,
          f.seq u = a ∧ f.seq v = b ∧ (Unital f ↔ Unital a) ∧
          ∀ g : StrictMap D T, g.seq u = a → g.seq v = b → g = f := by sorry

end WeakUnits.Cells.StrictMap
