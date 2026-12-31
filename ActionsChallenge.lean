module
public import Std
@[expose] public section
/-! # The strict functors of Proposition 14.2

The selectors have the walking point as their source. The equations
determine composition and both product actions on all cells.
No weak unit at the outer level is assumed. -/
/-! ## Cells over parallel boundaries and strict partial compositions -/
namespace WeakUnits.Fibres
universe u v
variable {B : Type u} {X : B → Type v} {directions : Nat} {P : Fin directions → B → B → B → Prop}
/-- A product of cells for each composable pair of boundaries. -/
abbrev Ops (Y : B → Type v) (P : Fin directions → B → B → B → Prop) := ∀ {i a b c}, P i a b c → Y a → Y b → Y c
/-- Associativity and interchange for all defined composites. -/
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
/-- Allowed products of boundaries below dimension d, with unique outputs and coherent triples and rectangles. -/
structure Signature (B : Type u) (d : Nat) (directions : Nat := 4) where
  P : Fin directions → B → B → B → Prop
  below : ∀ {i a b c}, P i a b c → i.val < d
  unique : ∀ {i a b c f}, P i a b c → P i a b f → c = f
  triple : ∀ {i a b c e f}, P i a b e → P i b c f →
    ∃ g, P i e c g ∧ P i a f g
  rect : ∀ {i j a b c d e f g h}, i < j → P j a b e → P j c d f →
    P i a c g → P i b d h → ∃ k, P i e f k ∧ P j g h k
variable {B : Type u} {d directions : Nat} {S : Signature B d directions}
/-- Cells over each boundary with strictly associative, interchanging products. -/
structure Layer (S : Signature B d directions) where
  X : B → Type u
  op : Ops X S.P
  laws : Strict (P := S.P) (Y := X) op
/-- The unique empty boundary in dimension zero supports no products. -/
def initial (directions : Nat := 4) : Signature PUnit.{u+1} 0 directions :=
  ⟨fun _ _ _ _ => False, fun h => False.elim h, fun h => False.elim h, fun h => False.elim h,
   fun _ h => False.elim h⟩
/-- A set viewed as a layer of objects. -/
def objects (O : Type u) (directions : Nat := 4) : Layer (initial directions) where
  X _ := O
  op h := False.elim h
  laws := ⟨fun h => False.elim h,fun _ h => False.elim h⟩
namespace Layer
variable (A : Layer S)
/-- A pair of parallel cells, the boundary of a cell one dimension higher. -/
structure Ends where
  wall : B
  src : A.X wall
  tgt : A.X wall
/-- Multiply boundaries componentwise in a lower direction or concatenate across a common middle face. -/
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
/-- The signature on pairs of parallel cells. -/
def next : Signature A.Ends (d+1) directions := ⟨A.Join,A.bound,A.unique,A.triple,A.rect⟩
end Layer
/-! ## Free extension by typed binary products, modulo associativity and interchange -/
/-- Typed expressions in generators and admissible binary products. -/
inductive Term (S : Signature B d directions) (G : B → Type u) : B → Type u
  | gen {a} (x : G a) : Term S G a
  | mul {i a b c} (p : S.P i a b c) : Term S G a → Term S G b → Term S G c
variable {G : B → Type u}
/-- The congruence generated by associativity and interchange. -/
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
/-- Equality of formal composites modulo the strict laws. -/
def laws (S : Signature B d directions) (G : B → Type u) (a : B) : Setoid (Term S G a) :=
  ⟨Eqn,⟨.same,.sym,.seq⟩⟩
/-- The product on equivalence classes of terms. -/
def node {i a b c} (p : S.P i a b c) :
    Quotient (laws S G a) → Quotient (laws S G b) → Quotient (laws S G c) :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (.mul p x y))
    (fun _ _ _ _ h k => Quotient.sound (Eqn.cong p h k))
/-- The free layer on the specified generators. -/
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
/-- A map over fixed boundaries respects all defined products. -/
def Preserves (Y Z : Layer S) (f : ∀ a, Y.X a → Z.X a) : Prop :=
  ∀ {i a b c} (p : S.P i a b c) (x : Y.X a) (y : Y.X b),
    f c (Y.op p x y) = Z.op p (f a x) (f b y)
end WeakUnits.Cells
namespace WeakUnits.Cells
open WeakUnits.Fibres
universe u
variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
/-- A change of boundaries taking composable pairs to composable pairs. -/
structure FaceMap (S : Signature B d directions) (T : Signature C d directions) where
  map : B → C
  joint : ∀ {i a b c}, S.P i a b c → T.P i (map a) (map b) (map c)
namespace FaceMap
variable (f : FaceMap S T)
/-- The identity on boundaries. -/
def ident (S : Signature B d directions) : FaceMap S S := ⟨id, fun h => h⟩
/-- Reindex cells along the boundary map. -/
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
end WeakUnits.Cells
namespace WeakUnits.Cells
universe u
variable {B C : Type u} {d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
/-! ## Identity actions and isomorphisms in successive ordinary truncations -/
/-- A relation on each fibre of parallel cells. -/
abbrev Parallel (A : Layer S) := ∀ b, A.X b → A.X b → Prop
variable {X : Layer S} (Y : Layer X.next) (i : Fin directions) (h : i.val = d)
/-- Cells one dimension higher with the given source and target. -/
abbrev Hom (Y : Layer X.next) {a} (x y : X.X a) := Y.X ⟨a,x,y⟩
/-- Composition along the common middle face. -/
def times {a} {x y z : X.X a} : Hom Y x y → Hom Y y z → Hom Y x z := Y.op (i := i) (Layer.Join.top h x y z)
/-- Left and right multiplication by the endomorphism preserve every incident cell up to the given relation. -/
def Acts (R : Parallel Y) {a} {x : X.X a} (e : Hom Y x x) : Prop :=
  (∀ (y : X.X a) (f : Hom Y x y), R _ (times Y i h e f) f) ∧
  (∀ (y : X.X a) (f : Hom Y y x), R _ (times Y i h f e) f)
/-- Two cells admit arrows in both directions whose composites act as units. -/
def Adjacent (R : Parallel Y) : Parallel X :=
  fun _ x y => ∃ f : Hom Y x y, ∃ g : Hom Y y x,
    Acts Y i h R (times Y i h f g) ∧ Acts Y i h R (times Y i h g f)
end WeakUnits.Cells
namespace WeakUnits.Cells
universe u
variable {B C E : Type u} {d directions : Nat} {S : Signature B d directions}
    {T : Signature C d directions} {U : Signature E d directions}
/-- A product-preserving map of layers over a given map of boundaries. -/
structure Step (f : FaceMap S T) (X : Layer S) (Y : Layer T) where
  val : ∀ a, X.X a → Y.X (f.map a)
  mult : Preserves X (f.pull Y) val
namespace Step
variable {f : FaceMap S T} {g : FaceMap T U} {X : Layer S} {Y : Layer T} {Z : Layer U}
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
variable {X' : Layer T} (p : Step f X X')
/-- Every cell with prescribed image boundary lifts modulo the target relation. -/
def OntoMod (M : Parallel X') : Prop :=
  ∀ a (y : X'.X (f.map a)), ∃ x, M _ (p.val a x) y
end Step
end WeakUnits.Cells
namespace WeakUnits.Cells.Native
variable {B C : Type} {d directions : Nat} {S : Signature B d directions}
    {i : Fin directions} {a b c : B} {A : Layer S}
/-- The boundary with the stated source and target. -/
abbrev bd (u v : A.X a) : A.Ends := ⟨a,u,v⟩
/-- A pair of boundary products in a lower direction. -/
abbrev low (p : S.P i a b c) (r s : A.X a) (t u : A.X b) :
    A.next.P i (bd r s) (bd t u) (bd (A.op p r t) (A.op p s u)) :=
  Layer.Join.low p r s t u
/-- Concatenation at the top available direction. -/
abbrev high (h : d < directions) (p q r : A.X a) :
    A.next.P ⟨d,h⟩ (bd p q) (bd q r) (bd p r) :=
  Layer.Join.top (A := A) (i := ⟨d,h⟩) rfl p q r
namespace Slice
/-- One fixed boundary with no lower products. -/
def signature (d : Nat) : Signature Unit d directions :=
  ⟨fun _ _ _ _ => False, fun h => False.elim h, fun h => False.elim h, fun h => False.elim h,
   fun _ h => False.elim h⟩
/-- Select one fibre by its boundary. -/
def atWall (S : Signature B d directions) (a : B) : FaceMap (signature (directions := directions) d) S :=
  ⟨fun _ => a,fun h => False.elim h⟩
end Slice
end WeakUnits.Cells.Native
variable {width : Nat}
namespace WeakUnits.Cells.Native.Labels
variable {B C : Type} {d : Nat} {S : Signature B d width} {T : Signature C d width}
    {a : B} {b : C} {A : Layer S} {A' : Layer T}
namespace Arrays.PointModel
/-- A single cell over each possible boundary. -/
def indiscrete (S : Signature B d width) : Layer S where
  X _ := Unit
  op _ _ _ := ()
  laws := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
/-- The one-object layer at depth d. -/
abbrev vertex (d : Nat) (width : Nat := 4) := indiscrete (Slice.signature (directions := width) d)
/-- Freely add one generator over each pair of parallel cells. -/
abbrev level (A : Layer S) := free A.next (fun _ => Unit)
end Arrays.PointModel
end WeakUnits.Cells.Native.Labels

/-! ## Towers and strict maps over a boundary -/
namespace WeakUnits.Cells.Native
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
/-- A sequence of layers, each indexed by the preceding parallel boundaries. -/
inductive Tower (w : Nat) : {B : Type} → {d : Nat} → Signature B d w → Nat → Type 1 where
  | last {B : Type} {d : Nat} {S : Signature B d w} (A : Layer S) : Tower w S 0
  | step {B : Type} {d n : Nat} {S : Signature B d w} (h : d < w) (A : Layer S)
      (U : Tower w A.next n) : Tower w S (n+1)
namespace Tower
/-- The outermost layer of a tower. -/
def layer {B : Type} {d n : Nat} {S : Signature B d w} (X : Tower w S n) : Layer S :=
  Tower.casesOn (motive := fun {_ _} S _ _ => Layer S) X (fun A => A) (fun _ A _ => A)
/-- A compatible sequence of strict maps on all layers. -/
inductive Strict : {B C : Type} → {d n : Nat} →
    {S : Signature B d w} → {T : Signature C d w} → FaceMap S T →
      Tower w S n → Tower w T n → Type 1 where
  | last {B C : Type} {d : Nat} {S : Signature B d w} {T : Signature C d w}
      {f : FaceMap S T} {A : Layer S} {A' : Layer T} (p : Step f A A') :
      Strict f (.last A) (.last A')
  | step {B C : Type} {d n : Nat} {S : Signature B d w} {T : Signature C d w}
      {f : FaceMap S T} {h : d < w} {A : Layer S} {A' : Layer T}
      {U : Tower w A.next n} {V : Tower w A'.next n}
      (p : Step f A A') (q : Strict p.next U V) :
      Strict f (.step h A U) (.step h A' V)
namespace Coord
/-- The map on the outermost layer. -/
def head {f : FaceMap S T} {U : Tower w S n} {V : Tower w T n} (p : Strict f U V) :
    Step f U.layer V.layer := by
  cases p with
  | last r => exact r
  | step r _ => exact r

variable {a : B} {A : Layer S} {U : Tower w A.next n} {i : Fin w} {b c : B}
/-! ## Equivalence in the truncation and the recursive unit test -/
/-- Recursive equivalence of parallel cells, with equality in the final layer. -/
def equivalent : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    (U : Tower w S n) → Parallel U.layer
  | _,_,_,_,.last _ => fun _ => Eq
  | _,d,_,_,.step h _ U => Adjacent U.layer ⟨d,h⟩ rfl (equivalent U)
/-- An endomorphism acting as a unit on both sides up to recursive equivalence. -/
def UnitCell (h : d < w) (U : Tower w A.next n) {a : B} {x : A.X a}
    (q : Cells.Hom U.layer x x) : Prop :=
  Acts U.layer ⟨d,h⟩ rfl (equivalent U) q
/-- The given product of two unit cells is a unit cell. -/
def preservesUnits (h : d < w) (U : Tower w A.next n) (p : S.P i a b c) : Prop :=
  ∀ (x : A.X a) (y : A.X b) (s : Cells.Hom U.layer x x) (t : Cells.Hom U.layer y y),
    UnitCell h U s → UnitCell h U t →
    UnitCell h U (x := A.op p x y) (U.layer.op (low p x x y y) s t)
/-- Preservation of units by an operation and by all of its induced operations on higher cells. -/
def ClosedOp : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    Tower w S n → {i : Fin w} → {a b c : B} → S.P i a b c → Prop
  | _,_,_,_,.last _,_,_,_,_,_ => True
  | _,_,_,_,.step h A U,_,a,b,_,p =>
    preservesUnits h U p ∧
      ∀ (x x' : A.X a) (y y' : A.X b), ClosedOp U (low p x x' y y')
/-- All compositions at the boundary preserve units recursively. -/
def ClosedAt (h : d < w) (U : Tower w A.next n) (a : B) :=
  ∀ x y z : A.X a, ClosedOp U (high h x y z)

/-! ## Translation by a strict map on the first or second factor -/
/-- The DK test for the action with the chosen map as left factor. -/
def leftDK : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap T S} → {V : Tower w T n} → {U : Tower w S n} → Strict f V U →
    {a z : B} → {b : C} → {i : Fin w} → S.P i (f.map b) a z → Prop
  | _,_,_,_,_,_,_,_,_,@Strict.last _ _ _ _ _ _ _ A' A p,a,_,b,_,j =>
    let op := fun v : A'.X b × A.X a => A.op j (p.val b v.1) v.2
    Function.Injective op ∧ Function.Surjective op
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ A _ U p q,_,z,b,_,j =>
    (∀ t, ∃ y x, equivalent (step h A U) z (A.op j (p.val b y) x) t) ∧
      ∀ y y' x x', leftDK q (b := bd y y') (low j (p.val b y) (p.val b y') x x')

/-- The DK test for the action with the chosen map as right factor. -/
def rightDK : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap T S} → {V : Tower w T n} → {U : Tower w S n} → Strict f V U →
    {a z : B} → {b : C} → {i : Fin w} → S.P i a (f.map b) z → Prop
  | _,_,_,_,_,_,_,_,_,@Strict.last _ _ _ _ _ _ _ A' A p,a,_,b,_,j =>
    let op := fun v : A.X a × A'.X b => A.op j v.1 (p.val b v.2)
    Function.Injective op ∧ Function.Surjective op
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ A _ U p q,_,z,b,_,j =>
    (∀ t, ∃ x y, equivalent (step h A U) z (A.op j x (p.val b y)) t) ∧
      ∀ x x' y y', rightDK q (b := bd y y') (low j x x' (p.val b y) (p.val b y'))
end Coord
namespace Strict
open Coord
variable {A : Layer S} {A' : Layer T} {f : FaceMap S T}
  {U : Tower w A.next n} {V : Tower w A'.next n}
/-- The indicated step preserves all acting units. -/
def keepsCells (h : d < w) (p : Step f A A') (q : Strict p.next U V) : Prop :=
  ∀ a (x : A.X a) (t : Cells.Hom U.layer x x), UnitCell h U t →
    UnitCell h V (x := p.val _ x) ((head q).val _ t)
/-- Preservation of acting units throughout a strict map of towers. -/
def preservesCells : {B C : Type} → {d n : Nat} → {S : Signature B d w} →
    {T : Signature C d w} → {f : FaceMap S T} → {X : Tower w S n} → {Y : Tower w T n} →
    Strict f X Y → Prop
  | _,_,_,_,_,_,_,_,_,.last _ => True
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ _ _ _ p q =>
      keepsCells h p q ∧ preservesCells q
/-- Surjectivity up to equivalence at each boundary, with bijections in the final layer. -/
def cellDK : {B C : Type} → {d n : Nat} → {S : Signature B d w} → {T : Signature C d w} →
    {f : FaceMap S T} → {U : Tower w S n} → {V : Tower w T n} → Strict f U V → Prop
  | _,_,_,_,_,_,_,_,_,.last p => ∀ a, Function.Injective (p.val a) ∧ Function.Surjective (p.val a)
  | _,_,_,_,_,_,_,_,_,@Strict.step _ _ _ _ _ _ _ _ h _ A' _ V p q =>
    p.OntoMod (equivalent (Tower.step h A' V)) ∧ cellDK q
/-- Test both directions on the classes at every actual boundary.
The relation in the last layer is equality. -/
def exactFibre {B C : Type} {d n : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n} (p : Strict f X Y) : Prop :=
  ∀ a, (∀ x y, equivalent X a x y ↔
    equivalent Y (f.map a) ((head p).val a x) ((head p).val a y)) ∧
    ∀ v, ∃ u, equivalent Y (f.map a) ((head p).val a u) v

/-- The exact fibre criterion in every degree. -/
def exactCells {B C : Type} {d n : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n} (p : Strict f X Y) : Prop :=
  Strict.rec (motive := fun _ _ _ _ => Prop)
    (fun b => exactFibre (.last b))
    (fun {_ _ _ _ _ _ _ h _ _ _ _} b q ih => exactFibre (.step (h := h) b q) ∧ ih) p
end Strict
end Tower
end
end WeakUnits.Cells.Native

/-! ## The walking point, the terminal object and the selectors -/
namespace WeakUnits.Cells.Native.J
noncomputable section
open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

/-- The proof of existence of a selector uses at most three inner
dimensions. The ambient signature may use any width up to four. -/
class UpToFour (width : Nat) : Prop where
  le : width ≤ 4


variable {B : Type} {d n : Nat} {S : Signature B d width} {A : Layer S} {a : B}
/-- The next direction exists within the ambient dimension. -/
theorem room {d n : Nat} (e : d+(n+1) ≤ width) : d < width :=
  Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right d n)) e

/-- The remaining layers fit after passing to the next boundary. -/
theorem rest {d n : Nat} (e : d+(n+1) ≤ width) : d+1+n ≤ width :=
  (Nat.add_right_comm d n 1) ▸ e

/-- One generator over every pair of parallel faces before the last layer.
The last layer has exactly one cell at each boundary. -/
def above : {B : Type} → {d : Nat} → {S : Signature B d width} →
    (A : Layer S) → (n : Nat) → d + (n+1) ≤ width → Tower width S (n+1)
  | _,_,_,A,0,e => .step (room e) A (.last (indiscrete A.next))
  | _,_,_,A,n+1,e => .step (room e) A (above (level A) n (rest e))

/-- The walking n-dimensional point starting in the indicated direction. -/
def point (d : Nat) : (n : Nat) → d+n ≤ width → Tower width (Slice.signature (directions := width) d) n
  | 0,_ => .last (vertex d width)
  | n+1,e => above (vertex d width) n e
/-- A tower with exactly one cell over each boundary. -/
def terminal : {B : Type} → {d : Nat} → (S : Signature B d width) → (n : Nat) → d+n ≤ width → Tower width S n
  | _,_,S,0,_ => .last (indiscrete S)
  | _,_,S,n+1,e => .step (room e) (indiscrete S) (terminal (indiscrete S).next n (rest e))
/-- The tests in this structure mention only the tower and its strict operations. -/
structure Choice (e : d+n ≤ width) (R : Tower width S n) {a : B} (p : R.layer.X a) where
  map : Strict (Slice.atWall S a) (point d n e) R
  preserves : map.preservesCells
  picks : ∀ b : (point d n e).layer.X (), (head map).val () b = p
variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}

/-- Idempotence up to equivalence and the left and right DK action tests for this selector. -/
def passes (h : d < width) (t : Choice e U q) : Prop :=
  equivalent U (bd x x) (U.layer.op (high h x x x) q q) q ∧
    (∀ y : A.X a, leftDK t.map (b := ()) (high h x x y)) ∧
    ∀ y : A.X a, rightDK t.map (b := ()) (high h y x x)

/-- A candidate admitting a selector passing both translation tests. -/
def intrinsicUnit (h : d < width) (e : d+1+n ≤ width) (q : U.layer.X (bd x x)) : Prop :=
  ∃ t : Choice e U q, passes h t
/-- The dimensions of the layers in a tower fit the given bound. -/
theorem boundary {U : Tower width S n} : d ≤ width → d+n ≤ width := by
  induction U with
  | last => exact id
  | @step B d n S h A U ih => exact fun _ => (Nat.add_right_comm d 1 n) ▸ ih h
/-- Every object over the indicated boundary admits an intrinsic unit. -/
def UnitsAt (h : d < width) (U : Tower width A.next n) (a : B) : Prop :=
  ∀ x : A.X a, ∃ q : Cells.Hom U.layer x x, intrinsicUnit h (boundary (U := U) h) q

/-- A recursive test in sets. No outer unit is required to test the inner operations. -/
def Cellular {B : Type} {d n : Nat} {S : Signature B d width} (X : Tower width S n) : Prop :=
  Tower.rec (motive := fun {_ _} _ _ _ => Prop) (fun _ => True)
    (fun h _ U tail => tail ∧ ∀ a, ClosedAt h U a ∧ UnitsAt h U a) X
variable {R : Tower width S n}

end
end WeakUnits.Cells.Native.J

/-! ## Strict products and the two action maps -/
namespace WeakUnits.Cells
noncomputable section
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
end
end WeakUnits.Cells

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

/-- Pair the cells of two layers over a common family of boundaries. -/
def pair (f : FaceMap R S) (g : FaceMap R T) (A : Layer S) (L : Layer T) : Layer R where
  X a := A.X (f.map a) × L.X (g.map a)
  op p x y := (A.op (f.joint p) x.1 y.1,L.op (g.joint p) x.2 y.2)
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ a b c e x y z
      exact Prod.ext (A.laws.1 (f.joint a) (f.joint b) (f.joint c) (f.joint e) _ _ _)
        (L.laws.1 (g.joint a) (g.joint b) (g.joint c) (g.joint e) _ _ _)
    intro _ _ _ _ _ _ _ _ _ _ _ ij a b c e l m x y z v
    exact Prod.ext (A.laws.2 ij (f.joint a) (f.joint b) (f.joint c) (f.joint e)
      (f.joint l) (f.joint m) _ _ _ _) (L.laws.2 ij (g.joint a) (g.joint b)
      (g.joint c) (g.joint e) (g.joint l) (g.joint m) _ _ _ _)

/-- Projection to the first layer. -/
def first (f : FaceMap R S) (g : FaceMap R T) (A : Layer S) (L : Layer T) :
    Step f (pair f g A L) A := ⟨fun _ x => x.1,fun _ _ _ => rfl⟩

/-- Projection to the second layer. -/
def second (f : FaceMap R S) (g : FaceMap R T) (A : Layer S) (L : Layer T) :
    Step g (pair f g A L) L := ⟨fun _ x => x.2,fun _ _ _ => rfl⟩

/-- A tower over the common boundaries with strict maps to both factors. -/
structure Cone (f : FaceMap R S) (g : FaceMap R T) (U : Tower w S n) (V : Tower w T n) where
  obj : Tower w R n
  fst : Strict f obj U
  snd : Strict g obj V

end
end WeakUnits.Cells.Native.Tower.Tensor

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B D : Type} {d n w : Nat}
    {S : Signature B d w} {R : Signature D d w}

variable {f g k : FaceMap R S} {i : Fin w}
    {A : Layer S} {L : Layer R} {U : Tower w S n} {V : Tower w R n}

/-- Lower directions are fixed on the chosen boundary.
The active directions of the domain lie above the binary product. -/
structure Operation (i : Fin w) (f g k : FaceMap R S) : Prop where
  along : ∀ a, S.P i (f.map a) (g.map a) (k.map a)
  higher : ∀ {j a b c}, R.P j a b c → i < j

/-- Apply the given multiplication to a pair of layer maps. -/
def Operation.pairing (o : Operation i f g k) (p : Step f L A) (q : Step g L A) : Step k L A where
  val a x := A.op (o.along a) (p.val a x) (q.val a x)
  mult := by
    intro j a b c r x y
    have u : p.val c (L.op r x y) = A.op (f.joint r) (p.val a x) (p.val b y) := p.mult r x y
    have v : q.val c (L.op r x y) = A.op (g.joint r) (q.val a x) (q.val b y) := q.mult r x y
    exact (congr (congrArg (A.op (o.along c)) u) v).trans (A.laws.2 (o.higher r)
      (f.joint r) (g.joint r) (o.along c) (o.along a) (o.along b) (k.joint r) _ _ _ _)

/-- The induced operation on pairs of parallel cells. -/
theorem Operation.next (o : Operation i f g k) (p : Step f L A) (q : Step g L A) :
    Operation i p.next q.next (o.pairing p q).next where
  along a := low (o.along a.wall) (p.val _ a.src) (p.val _ a.tgt) (q.val _ a.src) (q.val _ a.tgt)
  higher := by
    intro j a b c r
    cases r with
    | low r => exact o.higher r
    | @top h a => exact Nat.lt_of_lt_of_eq (S.below (o.along a)) h.symm

end
end WeakUnits.Cells.Native.Tower.Tensor

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
/-- Strict maps compose layer by layer. Products and translations
are fixed by their values on the last and successor layers. -/
structure Rules (w : Nat) where
  compose : ∀ {B C D : Type} {d n} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {f : FaceMap S T} {g : FaceMap T R}
    {U : Tower w S n} {V : Tower w T n} {L : Tower w R n},
      Strict f U V → Strict g V L → Strict (f.seq g) U L
  prod : ∀ {B C D : Type} {d n} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} (f : FaceMap R S) (g : FaceMap R T)
    (U : Tower w S n) (V : Tower w T n), Cone f g U V
  mul : ∀ {B D : Type} {d n} {S : Signature B d w} {R : Signature D d w}
    {i : Fin w} {f g k : FaceMap R S} {U : Tower w S n} {V : Tower w R n},
    Operation i f g k → Strict f V U → Strict g V U → Strict k V U

namespace Rules
variable {w : Nat}

/-- These equations check each of the two strict composites on
all levels, including multiplication in the transverse directions. -/
structure Laws (r : Rules w) : Prop where
  seq₀ : ∀ {B C D d} {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}
    {A : Layer S} {L : Layer T} {M : Layer R} {f : FaceMap S T} {g : FaceMap T R}
    (p : Step f A L) (q : Step g L M),
    r.compose (.last p) (.last q) = .last (p.seq q)
  seq₁ : ∀ {B C D d n} {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}
    {A : Layer S} {L : Layer T} {M : Layer R} {f : FaceMap S T} {g : FaceMap T R}
    {U : Tower w A.next n} {V : Tower w L.next n} {W : Tower w M.next n} (h : d < w)
    (p : Step f A L) (q : Step g L M) (u : Strict p.next U V) (v : Strict q.next V W),
    r.compose (.step (h := h) p u) (.step q v) = .step (p.seq q) (r.compose u v)
  prod₀ : ∀ {B C D d} {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}
    (f : FaceMap R S) (g : FaceMap R T) (A : Layer S) (L : Layer T),
    r.prod f g (.last A) (.last L) = ⟨.last (pair f g A L),.last (first f g A L),.last (second f g A L)⟩
  prod₁ : ∀ {B C D d n} {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}
    (f : FaceMap R S) (g : FaceMap R T) (h : d < w) (A : Layer S) (L : Layer T)
    (U : Tower w A.next n) (V : Tower w L.next n),
    r.prod f g (.step h A U) (.step h L V) =
      let P := r.prod (first f g A L).next (second f g A L).next U V
      ⟨.step h (pair f g A L) P.obj,.step _ P.fst,.step _ P.snd⟩
  mul₀ : ∀ {B D d} {S : Signature B d w} {R : Signature D d w}
    {A : Layer S} {M : Layer R} {i : Fin w} {f g k : FaceMap R S}
    (o : Operation i f g k) (p : Step f M A) (q : Step g M A),
    r.mul o (.last p) (.last q) = .last (o.pairing p q)
  mul₁ : ∀ {B D d n} {S : Signature B d w} {R : Signature D d w}
    {A : Layer S} {M : Layer R} {i : Fin w} {f g k : FaceMap R S}
    {U : Tower w A.next n} {W : Tower w M.next n} (h : d < w)
    (o : Operation i f g k) (p : Step f M A) (q : Step g M A)
    (u : Strict p.next W U) (v : Strict q.next W U),
    r.mul o (.step (h := h) p u) (.step q v) =
      .step (o.pairing p q) (r.mul (o.next p q) u v)

end Rules
end
end WeakUnits.Cells.Native.Tower.Tensor

namespace WeakUnits.Cells.Native.J
noncomputable section
open Tower (Strict)
open Tower.Coord
variable {width : Nat} {B : Type} {d n : Nat} {S : Signature B d width}
    {A : Layer S} {a : B} {U : Tower width A.next n} {h : d < width}
    {x : A.X a} {e : d+1+n ≤ width} {q : U.layer.X (bd x x)}
open Tower.Tensor
namespace Actions
/-- Surjectivity on each fibre below the last layer and bijectivity there. -/
def Covers {C : Type} {T : Signature C d width} {f : FaceMap S T}
    {X : Tower width S n} {Y : Tower width T n} (p : Strict f X Y) : Prop :=
  Strict.rec (motive := fun _ _ _ _ => Prop)
    (fun b => ∀ a, Function.Injective (b.val a) ∧ Function.Surjective (b.val a))
    (fun b _ ih => (∀ a, Function.Surjective (b.val a)) ∧ ih) p

/-- The map selecting a single boundary. -/
abbrev wall (S : Signature B d width) (a : B) := Slice.atWall S a
/-- The identity change of boundary at the base of a fibre. -/
abbrev root (d : Nat) (width : Nat := 4) := FaceMap.ident (Slice.signature (directions := width) d)

/-- A common source projecting to a fibre and acting on that fibre. -/
structure Span (X : Tower width S n) (a : B) where
  dom : Tower width (Slice.signature (directions := width) d) n
  projection : Strict (wall S a) dom X
  action : Strict (wall S a) dom X

/-- The common source is admissible, the projection a DK cover, and both legs preserve units. -/
def Span.Regular {X : Tower width S n} {a : B} (u : Span X a) : Prop :=
  Cellular u.dom ∧ Covers u.projection ∧
  u.projection.preservesCells ∧ u.projection.cellDK ∧ u.action.preservesCells

/-- A regular span whose action is a DK equivalence. -/
def Span.Equivalence {X : Tower width S n} {a : B} (u : Span X a) : Prop :=
  u.Regular ∧ u.action.cellDK

/-- Compose with an endomorphism in the left factor. -/
theorem leftOp (h : d < width) (x y : A.X a) :
    Operation ⟨d,h⟩ ((root (d+1) width).seq (wall A.next (bd x x))) (wall A.next (bd x y))
      (wall A.next (bd x y)) :=
  ⟨fun _ => high h x x y,fun v => False.elim v⟩

/-- Compose with an endomorphism in the right factor. -/
theorem rightOp (h : d < width) (x y : A.X a) :
    Operation ⟨d,h⟩ (wall A.next (bd y x)) ((root (d+1) width).seq (wall A.next (bd x x)))
      (wall A.next (bd y x)) :=
  ⟨fun _ => high h y x x,fun v => False.elim v⟩


variable (R : Rules width)

/-- The projection and left action on the product of the walking point and a hom. -/
def leftSpan (h : d < width) (t : Choice e U q) (y : A.X a) : Span U (bd x y) :=
  let P := R.prod (root (d+1) width) (wall A.next (bd x y)) (point _ _ e) U
  ⟨P.obj,P.snd,R.mul (leftOp h x y) (R.compose P.fst t.map) P.snd⟩

/-- The projection and right action on the product of a hom and the walking point. -/
def rightSpan (h : d < width) (t : Choice e U q) (y : A.X a) : Span U (bd y x) :=
  let P := R.prod (wall A.next (bd y x)) (root (d+1) width) U (point _ _ e)
  ⟨P.obj,P.fst,R.mul (rightOp h x y) P.fst (R.compose P.snd t.map)⟩

/-- The idempotence condition together with equivalence of both translation spans. -/
def translationTest (h : d < width) (t : Choice e U q) : Prop :=
  equivalent U (bd x x) (U.layer.op (high h x x x) q q) q ∧
    (∀ y, (leftSpan R h t y).Equivalence) ∧ ∀ y, (rightSpan R h t y).Equivalence

/-- The recursive rules have one solution in every width. -/
theorem rules (w : Nat) : ∃ r : Rules w, r.Laws ∧ ∀ s : Rules w, s.Laws → s = r := by sorry

/-- The two products give strict spans even before asking whether
the actions are equivalences. One passing selector at the object
also identifies the class by the ordinary identity test. -/
theorem proposition_14_2 [UpToFour width]
    {R : Rules width} (law : R.Laws) (r : Cellular U) (g : ClosedAt h U a)
    (e : d+1+n ≤ width) (q : Cells.Hom U.layer x x) :
    Nonempty (Choice e U q) ∧
    (∀ (t : Choice e U q) (y : A.X a),
      (leftSpan R h t y).Regular ∧ (rightSpan R h t y).Regular) ∧
    (∀ t : Choice e U q, intrinsicUnit h e q ↔ translationTest R h t) ∧
    (intrinsicUnit h e q ↔ ∃ t : Choice e U q, translationTest R h t) ∧
    (intrinsicUnit h e q ↔ ∀ t : Choice e U q, translationTest R h t) ∧
    (∀ p : Cells.Hom U.layer x x, intrinsicUnit h e p →
      (UnitCell h U q ↔ intrinsicUnit h e q) ∧
      (equivalent U (bd x x) q p ↔ intrinsicUnit h e q)) := by sorry

end Actions
end
end WeakUnits.Cells.Native.J
