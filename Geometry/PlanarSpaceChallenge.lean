module
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.Topology.Homotopy.Contractible
@[expose] public section

/-! # Proper presentations of free two-dimensional words

A table is a presentation by columns and rows, with labels on all intervals.
Grouping the finer rows separately in each finer column gives the refinement
order. The single cell with no proper cut is excluded. Connectivity is tested
on wires, including the external ones. The nerves below are ordinary category
nerves and the spaces are their geometric realizations.
-/
namespace WeakUnits.Obstruction

universe u

variable {V : Type} {E : V → V → Sort u} {x y z : V}

/-- A finite route through directed edges, traversed in either direction. -/
inductive Route (E : V → V → Sort u) (x : V) : V → Type u where
  | start : Route E x x
  | next {y z : V} : Route E x y → E y z → Route E x z
  | prev {y z : V} : Route E x y → E z y → Route E x z
end WeakUnits.Obstruction

namespace WeakUnits.Pasting
/-- A map [m] → [n]. Repetition, skipped vertices and constant maps are allowed. -/
structure Arrow (m n : Nat) where
  atV : ∀ i : Nat, i ≤ m → Nat
  bound : ∀ i h, atV i h ≤ n
  mono : ∀ i j hi hj, i ≤ j → atV i hi ≤ atV j hj
namespace Arrow
variable {m n : Nat}
/-- Image of the initial vertex. -/
def first (f : Arrow m n) := f.atV 0 (Nat.zero_le _)
/-- The image of the final vertex. -/
def last (f : Arrow m n) := f.atV m (Nat.le_refl _)
end Arrow
end WeakUnits.Pasting

namespace WeakUnits.Theta
open Pasting (Arrow)
variable {m n : Nat}
/-- The image of the source interval i traverses the target interval j. -/
def Cross (f : Arrow m n) (i : Fin m) (j : Fin n) : Prop :=
  f.atV i.val (Nat.le_of_lt i.isLt) ≤ j.val ∧ j.val < f.atV (i.val + 1) i.isLt
namespace Support.Ordinal
/-- An ordinal map is active when it preserves both endpoints. -/
def Active (f : Arrow m n) : Prop := f.first = 0 ∧ f.last = n
end Support.Ordinal
namespace Positive
/-- A strictly increasing ordinal map. -/
def Increasing (f : Arrow m n) :=
  ∀ i j hi hj, i < j → f.atV i hi < f.atV j hj
namespace Increasing
/-- A strictly increasing map crosses a nonempty interval at each step. -/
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

/-- A set viewed as a layer of objects. -/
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

/-- The signature on pairs of parallel cells. -/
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

/-- Equality of formal composites modulo the strict laws. -/
def laws (S : Signature B d directions) (G : B → Type u) (a : B) : Setoid (Term S G a) :=
  ⟨Eqn,⟨.same,.sym,.seq⟩⟩

/-- The product on equivalence classes of terms. -/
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

/-- The class of an atomic term. -/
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

/-- Horizontal multiplication of pieces. -/
abbrev H (a b c : Piece A) := Product A 0 a b c
/-- Vertical multiplication of pieces. -/
abbrev Vt (a b c : Piece A) := Product A 1 a b c

namespace Piece
variable {L : Layer A.next}
/-- The source cell with its boundary. -/
abbrev src (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.src⟩
/-- The target cell with its boundary. -/
abbrev tgt (x : Piece L) : Piece A := ⟨x.wall.wall,x.wall.tgt⟩
end Piece
/-- A two-dimensional term with its boundary. -/
abbrev Tile (G : U.Ends → Type) := Piece (free U.next G)
variable {G : U.Ends → Type}
namespace Tile
/-- A single generating box as a tile. -/
abbrev symbol {w : U.Ends} (g : G w) : Tile G := ⟨w,includeGen U.next g⟩
end Tile

/-- The facts about paths needed to compare vertical and horizontal splits. -/
structure Widths (U : Layer (objects O).next) where
  len : Piece U → Nat
  pos : ∀ x, 0 < len x
  add : ∀ {x y z}, H x y z → len z = len x + len y
  cut : ∀ {x y u v z}, H x y z → H u v z → len x = len u → x = u ∧ y = v

variable (D : Widths U)
/-- An assignment of a natural number to each generator. -/
structure Weight (G : U.Ends → Type) where
  onGen : ∀ {w}, G w → Nat

namespace Weight
variable (W : Weight G) {w : U.Ends}

/-- Add the generator weights over a formal expression. -/
def raw : ∀ {a}, Term U.next G a → Nat
  | _,.gen g => W.onGen g
  | _,.mul _ x y => raw x + raw y

/-- The weight is invariant under the defining equations. -/
theorem invariant {r s : Term U.next G w} (q : Eqn r s) : W.raw r = W.raw s := by
  induction q with
  | same => rfl
  | sym _ e => exact e.symm
  | seq _ _ e f => exact e.trans f
  | cong _ _ _ e f => simp only [raw,e,f]
  | assoc => exact Nat.add_assoc _ _ _
  | exchange => exact Nat.add_add_add_comm _ _ _ _

/-- The total weight of a tile, independent of its presentation. -/
def count (x : Tile G) : Nat := Quotient.lift W.raw (fun _ _ h => W.invariant h) x.val
end Weight

/-- Assign weight zero to unary boxes and one to all other boxes. -/
def branches (G : U.Ends → Type) : Weight G where
  onGen g := if D.len (Tile.symbol g).src = 1 ∧ D.len (Tile.symbol g).tgt = 1 then 0 else 1

/-- The number of branching boxes. -/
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

/-- The piece in the ith elementary interval. -/
def single (s : Blocks R n) (i : Fin n) := s.get (Nat.lt_succ_self i.val) i.isLt

/-- The composite over the whole nonempty string. -/
def all (s : Blocks R n) (w : 0 < n) := s.get w (Nat.le_refl _)
end Blocks

/-- A positive number of columns with a positive height in each. -/
structure Layout where
  width : Nat
  positive : 0 < width
  height : Fin width → Nat
  tall : ∀ i, 0 < height i

/-- The layout has more than one slot. -/
def Layout.proper (s : Layout) := 1 < s.width ∨ ∃ i, 1 < s.height i

/-- A proper presentation by columns and rows with the given total composite. -/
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
/-- A strictly increasing map of cuts preserving both endpoints. -/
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

/-- The vertical composite in a fine column that contributes to a given coarse row. -/
def block (b : Table x) {L : Layout} (f : Grouping L b.layout)
    (i : Fin L.width) (k : Fin (L.height i)) (j : Nat)
    (p : f.outer.map.atV i.val (Nat.le_of_lt i.isLt) ≤ j)
    (q : j < f.outer.map.atV (i.val+1) i.isLt) : Tile G :=
  let t : Fin b.layout.width := ⟨j,Nat.lt_of_lt_of_le q (f.outer.map.bound _ i.isLt)⟩
  let g := f.inner i t ⟨p,q⟩
  (b.rows t).get (g.strict.step k) (g.map.bound _ k.isLt)

/-- Each coarse tile equals the horizontal sum of its fine blocks. -/
def Matches (a b : Table x) (f : Grouping a.layout b.layout) :=
  ∀ i k, SumTo (f.outer.map.atV i.val (Nat.le_of_lt i.isLt))
    (f.outer.map.atV (i.val+1) i.isLt) (block b f i k)
    (f.outer.map.atV (i.val+1) i.isLt) ((a.rows i).single k)

end Grouping

/-- Existence of a grouping of the finer presentation giving the coarser one. -/
def Refines (a b : Table x) := ∃ f, Grouping.Matches a b f

/-- Some element has a least common upper bound with each element. -/
def Centred {A : Type} (R : A → A → Prop) :=
  ∃ b, ∀ a, ∃ u, R a u ∧ R b u ∧ ∀ z, R a z → R b z → R u z

/-- A proper vertical presentation of the tile into at least two rows. -/
structure StringOf (x : Tile G) where
  len : Nat
  long : 1 < len
  rows : Blocks Vt len
  total : rows.all (Nat.lt_trans Nat.zero_lt_one long) = x

/-- A subdivision of the rows preserving each coarse row composite. -/
def ColumnRefines (a b : StringOf x) : Prop :=
  ∃ f : Select a.len b.len, ∀ i : Fin a.len,
    a.rows.single i = b.rows.get (f.strict.step i) (f.map.bound _ i.isLt)

/-- View a vertical string as a single-column table. -/
def asTable (a : StringOf x) : Table x where
  layout := ⟨1,Nat.zero_lt_one,fun _ => a.len,fun _ => Nat.lt_trans Nat.zero_lt_one a.long⟩
  proper := Or.inr ⟨0,a.long⟩
  columns := ⟨fun _ _ => x, fun h k l =>
    False.elim ((Nat.not_lt_of_ge l) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) k))⟩
  rows _ := a.rows
  whole := rfl
  column _ := a.total.symm

end Tiling
namespace Wiring.Address
/-- The address of a wire as a finite list of child indices. -/ abbrev Name := List Nat
/-- The ordered list of wire addresses. -/ abbrev Forest := List Name
/-- Append each new child index to a given address. -/ def children (a : Name) (n : Nat) : Forest := (List.range n).map (fun j => a ++ [j])
/-- The first wire address, or the empty address for an empty list. -/ def first (l : Forest) : Name := l.headD []
/-- One root address for each input wire. -/ def roots (D : Widths U) (x : Tile G) : Forest := children [] (D.len x.src)
end Wiring.Address
end WeakUnits.Cells.Plane

namespace WeakUnits.Cells.Plane.Ports
open Wiring.Address
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {D : Widths U} {x y z : Tile G} {l m n : Forest}
    {P Q : Name → Name → Prop}
/-- Read the ith wire address, defaulting to the empty address. -/ def atWire (l : Forest) (i : Nat) : Name := l[i]?.getD []
/-- All input and output wires of a box are mutually incident. -/ def clique (l m : Forest) (a b : Name) := (a ∈ l ∨ a ∈ m) ∧ (b ∈ l ∨ b ∈ m)

/-- At a box, give its output wires new addresses below the first
input. Every pair of incident wires, including a repeated wire, is an edge. -/
inductive Draw (D : Widths U) : Tile G → Forest → Forest → (Name → Name → Prop) → Prop
  | box {w} (g : G w) (l : Forest) (p : l.length = D.len (Tile.symbol g).src) :
    Draw D (Tile.symbol g) l (children (first l) (D.len (Tile.symbol g).tgt))
      (clique l (children (first l) (D.len (Tile.symbol g).tgt)))
  | across {x y z : Tile G} {l r m s P Q} : H x y z →
    Draw D x l m P → Draw D y r s Q →
    Draw D z (l ++ r) (m ++ s) (fun a b => P a b ∨ Q a b)
  | down {x y z : Tile G} {l m n P Q} : Vt x y z →
    Draw D x l m P → Draw D y m n Q → Draw D z l n (fun a b => P a b ∨ Q a b)

/-- Every two vertices of the wire graph are joined by a path. -/ def Reachable (P : Name → Name → Prop) :=
  ∀ ⦃a b⦄, P a a → P b b → Nonempty (Obstruction.Route P a b)

end WeakUnits.Cells.Plane.Ports

namespace WeakUnits.Cells.Plane.Tiling
open Wiring.Address Ports
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}

/-- Lemma 10.1. In the connected case the inclusion of strings is an
order isomorphism. In the disconnected case the entire nerve contracts. -/
theorem horizontal_space (D : Widths U) (x : Tile G) :
    ∃ t : PartialOrder (Table x), t.le = Refines ∧
      ∃ m P, Draw D x (roots D x) m P ∧
        (∀ n Q, Draw D x (roots D x) n Q → n = m ∧ Q = P) ∧
        (¬ Reachable P → ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve (Table x)))) ∧
        (Reachable P →
          Function.Bijective (asTable (x := x)) ∧
            ∀ a b : StringOf x, asTable a ≤ asTable b ↔ ColumnRefines a b) := by
  sorry

/-- Lemma 10.4. This includes disconnected words as well. -/
theorem small_space (D : Widths U) (x : Tile G)
    (a : ¬ ∃ g : G x.wall, includeGen U.next g = x.val) (v : number D x ≤ 1) :
    ∃ t : PartialOrder (Table x), t.le = Refines ∧
      ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve (Table x))) := by
  sorry

end WeakUnits.Cells.Plane.Tiling
