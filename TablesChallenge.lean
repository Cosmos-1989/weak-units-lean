module
public import Std
@[expose] public section
/-! # Refining labelled subdivisions of free two-cells
Every nonempty interval carries its composite. A refinement may replace
a column by several columns with different vertical subdivisions. -/

namespace WeakUnits.Pasting
/-- A map [m] → [n]. Repetition, skipped vertices and constant maps are allowed. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n : Nat}
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)
end Arrow
end WeakUnits.Pasting

namespace WeakUnits.Theta
open Pasting (Arrow)
variable {m n : Nat}
def Cross (f : Arrow m n) (i : Fin m) (j : Fin n) : Prop :=
  f.atV i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧ j.val < f.atV (i.val + 1) i.isLt
namespace Support.Ordinal
def Active (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n
end Support.Ordinal
namespace Positive
def Increasing (f : Arrow m n) :=
  ∀ i j hi hj, i < j → f.atV i hi < f.atV j hj
namespace Increasing
theorem step {f : Arrow m n} (h : Increasing f) (i : Fin m) :
    f.atV i.val (Nat.le_of_lt i.isLt) < f.atV (i.val+1) i.isLt :=
  h _ _ _ _ (Nat.lt_succ_self _)
end Increasing
end Positive
end WeakUnits.Theta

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

theorem bound {i a b c} (p : A.Join i a b c) : i.val < d+1 := by
  cases p with
  | low p => exact Nat.lt_succ_of_lt (S.below p)
  | top h => exact Nat.lt_succ_of_le (Nat.le_of_eq h)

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

def laws (S : Signature B d directions) (G : B → Type u) (a : B) : Setoid (Term S G a) :=
  ⟨Eqn,⟨.same,.sym,.seq⟩⟩

def node {i a b c} (p : S.P i a b c) :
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

def includeGen (S : Signature B d directions) {a} (x : G a) : (free S G).X a :=
  Quotient.mk (laws S G a) (.gen x)
end WeakUnits.Cells

namespace WeakUnits.Cells.Plane
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next}
/-- An individual cell with all its boundary data. -/
structure Piece (A : Layer S) where
  wall : B
  val : A.X wall

/-- The partial product. Neither identities nor a value on unmatched
    boundaries are included. -/
inductive Product (A : Layer S) (i : Fin 4) : Piece A → Piece A → Piece A → Prop
  | join {a b c : B} (p : S.P i a b c) (x : A.X a) (y : A.X b) :
    Product A i ⟨a,x⟩ ⟨b,y⟩ ⟨c,A.op p x y⟩

abbrev H (a b c : Piece A) := Product A 0 a b c
abbrev Vt (a b c : Piece A) := Product A 1 a b c

namespace Piece
variable {L : Layer A.next}
abbrev src (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.src⟩
abbrev tgt (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.tgt⟩
end Piece
abbrev Tile (G : U.Ends → Type) := Piece (free U.next G)
variable {G : U.Ends → Type}
namespace Tile
abbrev symbol {w : U.Ends} (g : G w) : Tile G := ⟨w,includeGen U.next g⟩
end Tile

/-- The facts about paths needed to compare vertical and horizontal splits. -/
structure Widths (U : Layer (objects O).next) where
  len : Piece U → Nat
  pos : ∀ x, 0 < len x
  add : ∀ {x y z}, H x y z → len z = len x + len y
  cut : ∀ {x y u v z}, H x y z → H u v z → len x = len u → x = u ∧ y = v

variable (D : Widths U)
structure Weight (G : U.Ends → Type) where
  onGen : ∀ {w}, G w → Nat

namespace Weight
variable (W : Weight G) {w : U.Ends}

def raw : ∀ {a}, Term U.next G a → Nat
  | _,.gen g => W.onGen g
  | _,.mul _ x y => raw x + raw y

theorem invariant {r s : Term U.next G w} (q : Eqn r s) : W.raw r = W.raw s := by
  induction q with
  | same => rfl
  | sym _ e => exact e.symm
  | seq _ _ e f => exact e.trans f
  | cong _ _ _ e f => simp only [raw,e,f]
  | assoc => exact Nat.add_assoc _ _ _
  | exchange => exact Nat.add_add_add_comm _ _ _ _

def count (x : Tile G) : Nat := Quotient.lift W.raw (fun _ _ h => W.invariant h) x.val
end Weight

def branches (G : U.Ends → Type) : Weight G where
  onGen g := if D.len (Tile.symbol g).src = 1 ∧ D.len (Tile.symbol g).tgt = 1 then 0 else 1

abbrev number (x : Tile G) := (branches D G).count x

namespace Tiling
open Theta Theta.Positive
variable {x y : Tile G} {l m n k : Nat}
/-- Keep all interval labels. The endpoints alone need not determine
a factor. The multiplication law singles out the composite of any
consecutive block. -/
structure Blocks (R : Tile G → Tile G → Tile G → Prop) (n : Nat) where
  get : ∀ {a b : Nat}, a < b → b ≤ n → Tile G
  split : ∀ {a b c : Nat} (p : a < b) (q : b < c) (r : c ≤ n),
    R (get p (Nat.le_trans (Nat.le_of_lt q) r)) (get q r) (get (Nat.lt_trans p q) r)

namespace Blocks
variable {R : Tile G → Tile G → Tile G → Prop}

def single (s : Blocks R n) (i : Fin n) := s.get (Nat.lt_succ_self i.val) i.isLt

def all (s : Blocks R n) (w : 0 < n) := s.get w (Nat.le_refl _)
end Blocks

structure Layout where
  width : Nat
  positive : 0 < width
  height : Fin width → Nat
  tall : ∀ i, 0 < height i

def Layout.proper (s : Layout) := 1 < s.width ∨ ∃ i, 1 < s.height i

structure Table (x : Tile G) where
  layout : Layout
  proper : layout.proper
  columns : Blocks H layout.width
  rows : ∀ i, Blocks Vt (layout.height i)
  whole : columns.all layout.positive = x
  column : ∀ i, columns.single i = (rows i).all (layout.tall i)

/-- Successive horizontal products of the entries in a positive interval. -/
inductive SumTo (l u : Nat) (f : ∀ j, l ≤ j → j < u → Tile G) : Nat → Tile G → Prop
  | first (h : l < u) : SumTo l u f (l+1) (f l (Nat.le_refl _) h)
  | extend {i x y} (p : l < i) (q : i < u) :
    SumTo l u f i x → H x (f i (Nat.le_of_lt p) q) y → SumTo l u f (i+1) y
structure Select (m n : Nat) where
  map : Pasting.Arrow m n
  strict : Increasing map
  ends : Support.Ordinal.Active map

/-- For each source column and each target column that it covers,
a separate strictly increasing map selects the row boundaries. -/
structure Grouping (A B : Layout) where
  outer : Select A.width B.width
  inner : ∀ i j, Theta.Cross outer.map i j → Select (A.height i) (B.height j)

namespace Grouping
variable {a b : Table x} (f : Grouping a.layout b.layout)

def block (b : Table x) {L : Layout} (f : Grouping L b.layout)
    (i : Fin L.width) (k : Fin (L.height i)) (j : Nat)
    (p : f.outer.map.atV i.val (Nat.le_of_lt i.isLt) ≤ j)
    (q : j < f.outer.map.atV (i.val+1) i.isLt) : Tile G :=
  let t : Fin b.layout.width := ⟨j,Nat.lt_of_lt_of_le q (f.outer.map.bound _ i.isLt)⟩
  let g := f.inner i t ⟨p,q⟩
  (b.rows t).get (g.strict.step k) (g.map.bound _ k.isLt)

def Matches (a b : Table x) (f : Grouping a.layout b.layout) :=
  ∀ i k, SumTo (f.outer.map.atV i.val (Nat.le_of_lt i.isLt))
    (f.outer.map.atV (i.val+1) i.isLt) (block b f i k)
    (f.outer.map.atV (i.val+1) i.isLt) ((a.rows i).single k)

end Grouping

def Refines (a b : Table x) := ∃ f, Grouping.Matches a b f

def Centred {A : Type} (R : A → A → Prop) :=
  ∃ b, ∀ a, ∃ u, R a u ∧ R b u ∧ ∀ z, R a z → R b z → R u z

structure StringOf (x : Tile G) where
  len : Nat
  long : 1 < len
  rows : Blocks Vt len
  total : rows.all (Nat.lt_trans Nat.zero_lt_one long) = x

def ColumnRefines (a b : StringOf x) : Prop :=
  ∃ f : Select a.len b.len, ∀ i : Fin a.len,
    a.rows.single i = b.rows.get (f.strict.step i) (f.map.bound _ i.isLt)

def asTable (a : StringOf x) : Table x where
  layout := ⟨1,Nat.zero_lt_one,fun _ => a.len,fun _ => Nat.lt_trans Nat.zero_lt_one a.long⟩
  proper := Or.inr ⟨0,a.long⟩
  columns := ⟨fun _ _ => x, fun h k l =>
    False.elim ((Nat.not_lt_of_ge l) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) k))⟩
  rows _ := a.rows
  whole := rfl
  column _ := a.total.symm

theorem order (D : Widths U) (x : Tile G) :
    (∀ a : Table x, Tiling.Refines a a) ∧
    (∀ a b c : Table x, Tiling.Refines a b → Tiling.Refines b c → Tiling.Refines a c) ∧
    (∀ a b : Table x, Tiling.Refines a b → Tiling.Refines b a → a = b) :=
  by sorry

theorem horizontal (D : Widths U) (x : Tile G) :
    Function.Injective (asTable (x := x)) ∧
    (∀ a b : StringOf x, Tiling.Refines (asTable a) (asTable b) ↔ ColumnRefines a b) ∧
    ((∀ a b, ¬ H a b x) ↔ Function.Surjective (asTable (x := x))) ∧
    (∀ a b, H a b x → Centred (Tiling.Refines (x := x))) := by
  sorry

theorem small_joins (D : Widths U) (x : Tile G)
    (a : ¬ ∃ g : G x.wall, includeGen U.next g = x.val) (v : number D x ≤ 1) :
    Centred (Tiling.Refines (x := x)) := by
  sorry

theorem strings_centred (D : Widths U) (x : Tile G) (h : ∀ a b, ¬ H a b x)
    (a : ¬ ∃ g : G x.wall, includeGen U.next g = x.val) (v : number D x ≤ 1) :
    Centred (ColumnRefines (x := x)) := by
  sorry

end Tiling
end WeakUnits.Cells.Plane
